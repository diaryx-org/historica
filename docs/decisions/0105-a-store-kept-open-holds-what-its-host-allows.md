# 0105 — A store kept open holds what its host allows

A command reads each document once and holds it until it ends, so that asking
twice costs one read. It ends within a second, and what it held goes with it.
The hub keeps one store open in a Durable Object for as long as people read
it, and asks it for one page after another. There, holding everything that was
read comes to holding the whole history, parsed.

Measured on this repository, 691 revisions and 16 MB: the store took 23 MB to
open and 139 MB after two hundred and seventy pages, still climbing. A Durable
Object is ended at 128 MB. The last 329 commits of Diaryx, 54 MB, reached
209 MB.

## The decision

- **`Store::holding(bytes)` bounds what is held between questions.** At most
  that many bytes of the documents read out of `operations/`, and as many
  again of the file states replayed. Whichever would pass it is let go of
  whole, as the states always were at 64 MB.

- **It is the host's to say, and a command says nothing.** Without it a store
  holds what it held before. Only the host knows whether the store outlives
  the question, as only the host knows where a cache goes
  ([0078](0078-where-a-cache-is-kept.md)).

- **It never changes an answer.** What was let go of is read again and hashed
  again by whoever next wants it. What was *learned* is kept: which digests
  are absent, which are payloads, and which documents forget which. The pass
  that catalogues `operations/` still reads every document for what it
  forgets, and hands back parsed only what fits.

- **It is counted in the files' own bytes.** What they parse to is several
  times wider, and counting that would mean walking it. The number is a
  bound to choose by measuring, not a promise about the process.

- **It does not bound one question.** A merge holds what it is merging.

## What it costs

Replays that would have found a document in memory read it again. With 2 MB
held, a page of this repository's history takes about a quarter longer.

A digest nothing places makes the store scan `operations/` and find nothing.
An unbounded store does that once, and holds all it read. A bounded one does it
once for each such digest.
