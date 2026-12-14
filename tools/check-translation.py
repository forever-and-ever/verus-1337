"""Challenge translation checks against all 65,536 inputs of each Rust program.

The oracle executes both branches with plain rustc. It neither implements Rust
arithmetic in Python nor asks a solver whether the expressions are equivalent.
"""

import re
import subprocess
import sys
from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from tempfile import TemporaryDirectory


@dataclass(frozen=True, slots=True)
class Pair:
    left: str
    right: str
    hint: str = ""

    def source(self, name: str, *, verifying: bool) -> str:
        return f"""pub fn {name}(x: u8, y: u8) -> u8 {{
    {self.hint if verifying else ""}
    if cfg!(verus_keep_ghost_body) {{ {self.left} }} else {{ {self.right} }}
}}
"""

    def perturb(self, seed: int) -> "Pair":
        x, y = (seed * 127 + 173) % 256, (seed * 61 + 255) % 256
        mask = f"if x == {x} && y == {y} {{ 1u8 }} else {{ 0u8 }}"
        return replace(self, right=f"({self.right}) ^ ({mask})")


def identities() -> Iterator[Pair]:
    yield Pair("x ^ y", "(x | y) & !(x & y)")
    yield Pair("!(x & y)", "!x | !y")
    yield Pair("if x < y { x } else { y }", "if y < x { y } else { x }")
    yield Pair(
        "if (x as i8) < (y as i8) { x } else { y }",
        "if (x ^ 128) < (y ^ 128) { x } else { y }",
    )
    yield Pair(
        "if ((x as i8) >> 7) == -1 { y } else { !y }", "if x >= 128 { y } else { !y }"
    )
    yield Pair("((x as i8 as i16) >> 3) as u8 ^ y", "((x as i8) >> 3) as u8 ^ y")
    yield Pair(
        "(x as u16 * y as u16) as u8",
        "(y as u16 * x as u16) as u8",
        "assert(0 <= (x as int) * (y as int) <= u16::MAX) by(nonlinear_arith) "
        "requires 0 <= x <= 255, 0 <= y <= 255;",
    )
    yield Pair(
        "((x as u16) + (y as u16)) as u8", "((x as i8 as i16) + (y as i8 as i16)) as u8"
    )
    yield Pair(
        "if (x & 1 == 0) != (y & 1 == 0) { x } else { 3u8 }",
        "if (x ^ y) & 1 != 0 { x } else { 3u8 }",
    )
    yield Pair("if x == y { x } else { !y }", "if x != y { !y } else { y }")
    yield Pair(
        "x >> (y & 7)",
        "(x as u16 >> (y as u16 % 8)) as u8",
        "assert((y & 7u8) < 8u8) by(bit_vector);",
    )
    yield Pair("if x > y { x-y } else { y-x }", "if x >= y { x-y } else { y-x }")
    yield Pair(
        "if x <= y && (x | y) != 0 { x } else { 0u8 }", "if y >= x { x } else { 0u8 }"
    )
    yield Pair("if x < 128 { x + 128 } else { x - 128 }", "x ^ 128")
    for k in (1, 2, 3, 5, 7):
        yield Pair(f"(x / {2**k}) ^ y", f"(x >> {k}) ^ y")
        yield Pair(f"y % {2**k} | x", f"y & {2**k - 1} | x")
        yield Pair(f"((x as u16) << {k}) as u8 ^ y", f"(x << {k}) ^ y")
        for op in ("%", "/"):
            yield Pair(
                f"((x as i8) {op} {k + 1}i8) as u8 ^ y",
                f"((x as i8 as i16) {op} {k + 1}i16) as u8 ^ y",
            )


def native(root: Path, cases: list[Pair], opt: str, *cfg: str) -> bytes:
    src = root / "native.rs"
    exe = root / "native"
    bodies = "".join(p.source(f"f{i}", verifying=False) for i, p in enumerate(cases))
    names = ", ".join(f"f{i}" for i in range(len(cases)))
    src.write_text(
        bodies
        + f"""
fn main() {{
    use std::io::Write;
    let fs: &[fn(u8, u8) -> u8] = &[{names}];
    let mut out = Vec::new();
    for f in fs {{
        for x in 0..=255 {{
            for y in 0..=255 {{ out.push(f(x, y)); }}
        }}
    }}
    std::io::stdout().write_all(&out).unwrap();
}}
"""
    )
    subprocess.run(
        ["rustc", "--edition=2021", "-Aunused", opt, *cfg, src, "-o", exe], check=True
    )
    data = subprocess.check_output([exe])
    if len(data) != 65536 * len(cases):
        raise RuntimeError("incomplete native output")
    return data


def check(verus: Path, src: Path, opt: str, witness: int | None) -> None:
    cmd = [
        str(verus),
        "--no-cheating",
        "--check-translation",
        "probe",
        opt,
        "--crate-type=lib",
        str(src),
    ]
    # A successful plain check is followed by the Verus erasure. A failed
    # preflight stops compilation, so challenge the other pass separately.
    for args in [["--check-plain"]] if witness is None else [["--check-plain"], []]:
        run = subprocess.run(
            cmd + args, check=False, capture_output=True, text=True, timeout=60
        )
        if witness is None:
            if run.returncode == 0 and "MIR checks: 2" in run.stdout:
                continue
        else:
            mode = "plain Rust" if args else "Verus"
            message = f"{mode} translation of probe: SST and executable MIR return different values"
            match = re.search(r"arg1=#x([0-9a-f]{2}), arg2=#x([0-9a-f]{2})", run.stderr)
            if (
                run.returncode != 0
                and message in run.stderr
                and match
                and int(match[1] + match[2], 16) == witness
            ):
                continue
        raise RuntimeError(
            f"expected witness {witness} for {cmd + args}\n{src.read_text()}\n{run.stdout}{run.stderr}"
        )


def sweep(root: Path, verus: Path, opt: str) -> None:
    cases = [q for i, p in enumerate(identities()) for q in (p, p.perturb(i))]
    left = native(root, cases, opt, "--cfg", "verus_keep_ghost_body")
    right = native(root, cases, opt)
    src = root / "probe.rs"
    for i, pair in enumerate(cases):
        span = slice(i * 65536, (i + 1) * 65536)
        differences = [
            j for j, (a, b) in enumerate(zip(left[span], right[span])) if a != b
        ]
        if len(differences) != i % 2:
            raise RuntimeError(
                f"invalid control: {pair}, {len(differences)} differing inputs"
            )
        src.write_text(
            "use vstd::prelude::*; verus! {\n"
            + pair.source("probe", verifying=True)
            + "}\n"
        )
        check(verus, src, opt, differences[0] if differences else None)
    print(
        f"{opt}: {len(left):,} native comparisons; {len(cases) // 2} identities and as many exact witnesses in both erasures"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 tools/check-translation.py path/to/verus")
    with TemporaryDirectory() as scratch:
        for level in (0, 3):
            sweep(Path(scratch), Path(sys.argv[1]), f"-Copt-level={level}")
