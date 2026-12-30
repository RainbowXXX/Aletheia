#![forbid(unsafe_code)]

pub mod check;
pub mod level;
pub mod sexpr;
pub mod syntax;

pub const DEFAULT_FUEL: usize = 10_000;
