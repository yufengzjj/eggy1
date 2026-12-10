//! The error a run ends with.

/// An error of a run: a failed `assert`, a function that could not run, or one the host gave.
#[derive(Clone, PartialEq)]
pub struct Error(Box<Message>);

/// The message of an `Error`, boxed so that an `Error` is one pointer and a `Result` holding one
/// comes back in registers.
#[derive(Clone, PartialEq)]
struct Message(String);

impl Error {
    /// The error that says `message`.
    pub fn new(message: impl Into<String>) -> Error {
        Error::of(message.into())
    }

    fn of(message: String) -> Error {
        Error(Box::new(Message(message)))
    }

    /// What it says.
    pub fn message(&self) -> &str {
        &self.0.0
    }

    /// Records it as the error of the run under way, for a nested run that cannot return it:
    /// every later step of the run gives it.
    pub fn fail(&self) {
        crate::interp::eval::fail(self)
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.0.0)
    }
}

impl std::fmt::Debug for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_tuple("Error").field(&self.0.0).finish()
    }
}

impl std::error::Error for Error {}
