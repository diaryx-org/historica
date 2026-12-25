//! The steps, one for each boundary at which the stored form changed, and the
//! forms no step brings forward.
//!
//! A step takes a store from the form it is named for to the next one in
//! [`Form::ALL`], and only that far. Adding the next form is a module here
//! and one entry in [`STEPS`]; a step already listed is never edited, because
//! a store migrated last year and one migrated today must come out the same
//! (decision 0109).

use std::path::PathBuf;

use crate::stage::Stage;
use crate::{Error, Form, StepOutcome};

mod rc1;
pub(crate) mod revision;
mod v0_2;

/// One boundary: what a store in `from` holds that `to` does not, and how
/// it is restated.
pub(crate) struct Step {
    /// The form the step reads.
    pub(crate) from: Form,
    /// The form it writes.
    pub(crate) to: Form,
    /// A file below the store that only `from`, of all the forms from it on,
    /// would hold, or `None` where the store holds nothing this step would
    /// restate.
    pub(crate) holds: fn(&Stage<'_>) -> Result<Option<PathBuf>, Error>,
    /// Restate what `holds` looks for. Everything else is left as it is, so a
    /// store holding none of it comes out unchanged.
    pub(crate) restate: fn(&mut Stage<'_>) -> Result<StepOutcome, Error>,
}

/// A form no step brings forward.
pub(crate) struct Unsupported {
    /// The form.
    pub(crate) form: Form,
    /// A file below the store that is in this form, or `None`.
    pub(crate) holds: fn(&Stage<'_>) -> Result<Option<PathBuf>, Error>,
}

/// Every step, oldest first. Each one's `to` is the next one's `from`, and the
/// last one's is [`Form::LATEST`].
pub(crate) const STEPS: &[Step] = &[rc1::STEP];

/// Every form older than the first step's, oldest first.
pub(crate) const UNSUPPORTED: &[Unsupported] = &[v0_2::UNSUPPORTED];

#[cfg(test)]
mod tests {
    use super::{STEPS, UNSUPPORTED};
    use crate::Form;

    #[test]
    fn every_form_is_unsupported_or_a_step_or_the_latest() {
        let mut said: Vec<Form> = UNSUPPORTED
            .iter()
            .map(|unsupported| unsupported.form)
            .collect();
        said.extend(STEPS.iter().map(|step| step.from));
        said.push(Form::LATEST);
        assert_eq!(said, Form::ALL, "oldest first, each once");
        for pair in STEPS.windows(2) {
            assert_eq!(pair[0].to, pair[1].from);
        }
        for step in STEPS {
            assert!(step.from < step.to);
        }
        assert_eq!(STEPS.last().map(|step| step.to), Some(Form::LATEST));
    }
}
