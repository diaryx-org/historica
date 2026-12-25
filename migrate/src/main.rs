//! `historica-migrate`: the command over the [`historica_migrate`] library.
//!
//! `historica-migrate <store>` says what form a store is in and writes
//! nothing; `historica-migrate <store> <new store>` brings it to the form this
//! Historica reads.

use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    match &arguments[..] {
        [store] => match historica_migrate::survey(store) {
            Ok(survey) => {
                print!("{survey}");
                ExitCode::SUCCESS
            }
            Err(error) => failed(&error),
        },
        [from, to] => match historica_migrate::migrate(from, to) {
            Ok(outcome) => {
                print!("{outcome}");
                ExitCode::SUCCESS
            }
            Err(error) => failed(&error),
        },
        _ => {
            eprintln!("usage: historica-migrate <store> [<new store>]");
            eprintln!();
            eprintln!("With <store> alone, says which form the `history` folder an earlier");
            eprintln!("Historica wrote is in, and writes nothing. With <new store>, copies it");
            eprintln!("there in the form this Historica reads. <store> is never changed.");
            ExitCode::from(2)
        }
    }
}

fn failed(error: &historica_migrate::Error) -> ExitCode {
    eprintln!("historica-migrate: {error}");
    ExitCode::FAILURE
}
