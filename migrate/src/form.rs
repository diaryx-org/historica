//! The forms a store has been written in, oldest first.

use std::fmt;

/// A form a store can be in: what a span of releases wrote, up to the next
/// release whose writing an earlier reader would refuse or this one restates.
///
/// Forms are ordered oldest first, so `Form::Rc1 < Form::V1`. The list, and
/// what each release wrote, is in the crate's documentation.
///
/// A store records none of this. From v1.0.0-rc.1 on, `historica.txt` begins
/// with the unnumbered preamble and its header block is empty, so a store's
/// form is read from what it holds: see [`survey`](crate::survey).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum Form {
    /// Numbered preambles: `historica-v0` to `historica-v5` at the top of
    /// `historica.txt` and of every document. Written by v0.2.0 and by the
    /// development between it and rc.1. No step brings it forward.
    V0_2,
    /// The unnumbered preamble, and a `bytes` line that stops at its digest.
    /// Written by v1.0.0-rc.1 to rc.7; rc.1 to rc.4 also kept their caches in
    /// a `cache/` directory inside the store.
    Rc1,
    /// A `bytes` line states its size, and a store holds no cache. First
    /// written by v1.0.0-rc.8, and the form Historica 1.0 reads.
    V1,
}

impl Form {
    /// Every form, oldest first.
    pub const ALL: [Form; 3] = [Form::V0_2, Form::Rc1, Form::V1];

    /// The form the `historica` library this crate is built with reads, and
    /// the only one its `check` can judge.
    pub const LATEST: Form = Form::V1;

    /// The tag of the first release that wrote this form.
    pub fn first_written_by(self) -> &'static str {
        match self {
            Form::V0_2 => "v0.2.0",
            Form::Rc1 => "v1.0.0-rc.1",
            Form::V1 => "v1.0.0-rc.8",
        }
    }

    /// The releases that wrote this form, in words.
    pub fn written_by(self) -> &'static str {
        match self {
            Form::V0_2 => "v0.2.0, and the development builds before v1.0.0-rc.1",
            Form::Rc1 => "v1.0.0-rc.1 to v1.0.0-rc.7",
            Form::V1 => "v1.0.0-rc.8 and later",
        }
    }
}

impl fmt::Display for Form {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the form {} wrote", self.written_by())
    }
}
