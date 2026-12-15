#![allow(unused)]

use std::process::Command;

/// Finds the path for the line_count binary
///
/// Should correctly find it for both `cargo test` and `cargo nextest`, and
/// find the correct build (release/debug)
pub fn line_count_path() -> std::path::PathBuf {
    let bin_name_str = std::env::var("CARGO_BIN_EXE_line_count")
        .or(std::env::var("NEXTEST_BIN_EXE_line_count"))
        .unwrap();

    std::path::Path::new(&bin_name_str).to_owned()
}

/// Finds the path to `vstd`, based on relative location to `line_count`'s Cargo.toml
pub fn vstd_path() -> std::path::PathBuf {
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    std::path::Path::new(&manifest_dir).join("../../vstd")
}

/// Finds the path to `examples`, based on relative location to `line_count`'s Cargo.toml
pub fn examples_path() -> std::path::PathBuf {
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    std::path::Path::new(&manifest_dir).join("../../../examples")
}

/// Finds the path to `test_cases`, based on relative location to `line_count`'s Cargo.toml
pub fn test_cases_path() -> std::path::PathBuf {
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    std::path::Path::new(&manifest_dir).join("./test_cases")
}

pub fn run_line_count(path: impl AsRef<std::path::Path>) -> std::io::Result<String> {
    let output = Command::new(line_count_path()).arg(path.as_ref()).output()?;
    if !output.status.success() {
        return Err(std::io::Error::other(format!(
            "line_count exited with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    String::from_utf8(output.stdout).map_err(std::io::Error::other)
}
