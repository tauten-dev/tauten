//! Opens HTTP without a capability.

/// Starts a request to a fixed address.
#[must_use]
pub fn fetch() -> ureq::Request {
    ureq::get("http://example.invalid/")
}

/// Builds an agent with ambient network access.
#[must_use]
pub fn agent() -> ureq::Agent {
    ureq::Agent::new_with_defaults()
}
