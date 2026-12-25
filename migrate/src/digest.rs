//! The name a document has: the SHA-256 of its bytes, in lowercase hex.
//!
//! Held here rather than taken from `historica::format::digest`, which names
//! documents in whatever form the library reads. Every form this crate knows
//! names them this way, and a step must go on doing so after the library
//! moves on (decision 0109).

use sha2::{Digest as _, Sha256};

/// What `shasum -a 256` prints for `bytes`, without the file name.
pub(crate) fn digest(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for byte in Sha256::digest(bytes).iter() {
        out.push(HEX[usize::from(byte >> 4)] as char);
        out.push(HEX[usize::from(byte & 0xf)] as char);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::digest;

    #[test]
    fn the_digest_is_the_one_the_library_names_a_document_by() {
        for bytes in [&b""[..], b"historica\n", &[0, 255, 13, 10]] {
            assert_eq!(digest(bytes), historica::format::digest(bytes).to_string());
        }
        assert_eq!(
            digest(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }
}
