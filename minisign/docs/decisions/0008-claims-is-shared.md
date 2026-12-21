# 0008 — `claims/` is shared

Historica's decision 0104 gives `claims/<tool>/` to whichever tool takes the
name. `verify` called every file under `claims/` that is neither a claim nor a
signature `Foreign`, so a store with git signatures in it would have had a note
for each.

- **A `Foreign` note is for where this tool files things**: directly in
  `claims/`, in a month, and in `heads/`. A stray file there may be a claim
  under the wrong name, which is what the note is for. Anywhere else it is
  another tool's.
- **A claim is still read wherever it is.** 0003 promised that of any
  `*.claim.txt` at any depth, and a claim in an odd place still counts.

No other tool's name is in this one.
