//! The error a run ends with.

/// An error of a run: a failed `assert`, a function that could not run, or one the host gave.
#[derive(Clone, Debug, PartialEq)]
pub struct Error(Box<String>);

impl Error {
    /// The error that says `message`.
    pub fn new(message: impl Into<String>) -> Error {
        Error(Box::new(message.into()))
    }

    /// What it says.
    pub fn message(&self) -> &str {
        &self.0
    }

    /// Records it as the error of the run under way, for a nested run that cannot return it:
    /// every later step of the run gives it.
    pub fn fail(&self) {
        crate::interp::eval::fail(self)
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}
