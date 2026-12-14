use std::{path::PathBuf, process::Command};

use anyhow::{Context, Result, bail};

use crate::{Crate, Toolchain, external_deps};

pub fn get_verus_version(mark_dirty: bool) -> Result<(String, String)> {
    // The public version and the dependency pin must identify the same
    // object even if the checkout advances while we build.
    let record = run_command(&[
        "git",
        "show",
        "-s",
        "--no-show-signature",
        "--abbrev=7",
        "--format=%H %h %cs",
        "HEAD",
    ])?;
    let pattern = regex::Regex::new(r"^([0-9a-f]+) ([0-9a-f]+) (\d{4})-(\d{2})-(\d{2})$")
        .context("invalid version pattern")?;
    let (_, [full, short, year, month, day]) = pattern
        .captures(record.trim())
        .context(format!("unexpected Git version {record:?}"))?
        .extract();

    let dirty = if !mark_dirty || run_command(&["git", "diff", "--quiet", full]).is_ok() {
        ""
    } else {
        ".dirty"
    };

    Ok((format!("0.{year}.{month}.{day}.{short}{dirty}"), full.into()))
}

/// Shared by create-manifest and the source build of cargo-verus.
pub fn create_toolchain(is_rolling: bool) -> Result<Toolchain> {
    let (verus, rev) = get_verus_version(false)?;
    let vstd = if is_rolling {
        Crate::GitCommit { git: "https://github.com/forever-and-ever/verus-1337.git".into(), rev }
    } else {
        // For a stable release, use the latest published version.
        const VSTD_CARGO_TOML: &str = "vstd/Cargo.toml";
        let contents = std::fs::read_to_string(VSTD_CARGO_TOML)
            .context(format!("reading `{VSTD_CARGO_TOML}`"))?;
        let table: toml::Table =
            contents.parse().context(format!("parsing `{VSTD_CARGO_TOML}`"))?;
        let value = table
            .get("package")
            .context("looking up key `package`")?
            .get("version")
            .context("looking up key `version`")?;
        let toml::Value::String(version) = value else {
            bail!("version is not a string");
        };
        Crate::Registry(version.into())
    };
    let z3 = external_deps::Z3_VERSION.to_string();
    let cvc5 = external_deps::CVC5_VERSION.to_string();
    let singular = external_deps::SINGULAR_VERSION.to_string();
    Ok(Toolchain { verus, vstd, z3, cvc5, singular })
}

/// Get the existing Git files that determine the current `HEAD` commit.
///
/// This works for ordinary repositories, linked worktrees, both symbolic and detached `HEAD`s,
/// and packed refs.
pub fn get_git_head_paths() -> Result<Vec<PathBuf>> {
    let mut paths = vec![get_git_path("HEAD")?.context("Git HEAD is missing")?];

    if let Ok(head_ref) = run_command(&["git", "symbolic-ref", "--quiet", "HEAD"])
        && let Some(path) = get_git_path(head_ref.trim())?
    {
        paths.push(path);
    }

    if let Some(path) = get_git_path("packed-refs")? {
        paths.push(path);
    }

    Ok(paths)
}

/// Get the absolute path to a Git file when it exists.
fn get_git_path(path: &str) -> Result<Option<PathBuf>> {
    let path = run_command(&["git", "rev-parse", "--path-format=absolute", "--git-path", path])?;
    let path = PathBuf::from(path.trim());
    Ok(path.exists().then_some(path))
}

fn run_command(program_and_args: &[&str]) -> Result<String> {
    let mut command = Command::new(program_and_args[0]);
    command.args(&program_and_args[1..]);
    let result = command.output().with_context(|| format!("running {command:?}"))?;
    if !result.status.success() {
        bail!("failed to run {command:?}");
    }
    let output = String::from_utf8(result.stdout)
        .with_context(|| format!("reading output of {command:?}"))?;
    Ok(output)
}
