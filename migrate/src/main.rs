//! `historica-migrate <store> <new store>`: the command over [`historica_migrate::migrate`].

use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args_os().skip(1).map(PathBuf::from);
    let (Some(from), Some(to), None) = (arguments.next(), arguments.next(), arguments.next())
    else {
        eprintln!("usage: historica-migrate <store> <new store>");
        eprintln!();
        eprintln!("Copies <store>, the `history` folder an earlier Historica wrote, to");
        eprintln!("<new store> in the form Historica 1.0 reads. <store> is not changed.");
        return ExitCode::from(2);
    };
    match historica_migrate::migrate(&from, &to) {
        Ok(outcome) => {
            print!("{outcome}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("historica-migrate: {error}");
            ExitCode::FAILURE
        }
    }
}
