# 0032 — A merge states its resolution

This is the second half of `historica-v3`, and the deeper one. 0031 gave the
hand replayer a checkpoint; this gives them the one thing they could not do
at all, and removes the one place where "readable without the tool" was
quietly untrue.

The untruth, stated plainly. A recorded merge's content is a delta against
*the algorithmic merge result*: `record --merge` diffs the folder against
what the event-graph walk produces, so the operations it writes are
positioned into a state only that algorithm can supply. Every revision
downstream of a merge therefore materialises only through a correct Fugue
implementation — forever, on every reader, in every language. 0007 said
"nothing a merge needs is ever written down" and meant it as a virtue; for
an unrecorded, in-flight merge it still is one. For a *recorded* merge it
means the merge algorithm is part of the format's meaning, which is exactly
the kind of dependency the readable files exist to not have. A tool-less
reader hits it as a cliff: no amount of patience with `shasum` and
arithmetic replays a file past a merge. A tool-less writer hits it as a
wall: there is no legal way to write "I read both sides, and here is the
result", because the only spelling of a resolution is a delta from a state
they cannot compute.

## The decision

- **A merge revision states a resolution for every file its parents
  disagree about.** Where the parents' states for a file are identical,
  nothing is stated and the content is that state — the rule a reader can
  check without any algorithm. Where they differ, the revision's `edit`
  line names a **resolution document**.
- **A resolution is a sequence of references and insertions, in file
  order.** `keep <digest> <first> <count>` takes a run of items from an
  existing document — the items 0007 already names `(R, i)`, counted in
  document order — and a bare `insert` with `+` lines mints new ones. The
  assembled sequence *is* the file at the merge. No positions, no parent
  state, no algorithm: concatenation.
- **A resolution never restates content that has an identity.** This is the
  load-bearing choice, argued below: restated bytes would be new items, and
  the first merge reaching across this one would meet every line twice —
  once under its old name from the other branch, once under its new name
  here — and keep both. References preserve identity, so merging across a
  recorded merge stays ordinary.
- **The resolution states its result**, as every v3 document does, so a
  hand-assembled resolution is verified by `shasum` like everything else.
  0031 landed first because this is what it is for.
- **The event-graph merge demotes to proposing.** `merge` still computes
  the Fugue result — it is how the tool previews an uncommitted merge and
  drafts the resolution a person then edits and records. What it stops
  being is load-bearing for reading: recorded history replays by
  arithmetic and reference-following alone, and an implementation with no
  merge algorithm at all can materialise every recorded revision.
- **0012 stands untouched.** Nothing conflicted is recorded; two heads are
  still the conflict; marker lines are still refused at record time. What
  is recorded is the *resolution*, which was always going to be recorded —
  the change is that it is now recorded whole instead of as a delta from a
  computation.

## Why references, and not the two easier spellings

**Restating content — a payload, or a full re-insert.** The obvious
spelling, and wrong in a way that only shows up one merge later. A payload
of the resolved file mints a new identity for every line. Take branches A
and B merged in R, and a third branch C, taken from B before the merge,
edited concurrently. Merging C with a descendant of R walks an event graph
holding B's lines twice: as B's items, surviving on C's side with C's
edits, and as R's restated copies on the other. Two items are two items —
the merge keeps both, and every line B contributed appears twice in the
result. The whole reason 0008 gave files identities — so that no heuristic
recovers a connection later — applies to lines with more force, because
there are thousands of them and they are one edit apart from not matching.

**A delta against one named parent.** Position the merge's operations into
parent A's state — arithmetic again, no algorithm. But B's contributions
then arrive as the delta's insertions, which are new items again, and the
duplication returns wearing different clothes. Any spelling in which the
other side's lines are written down as fresh text has this defect. The only
spelling that does not is the one where surviving lines are *named* rather
than restated — and 0007 already gave every line a name.

**What references cost** is that a resolution is not self-contained prose:
reading it means opening the documents it names. The store's arrangement
already answers this — the named documents are filed, readably, under the
revisions that wrote them — and the `keep` runs are short, because runs are
exactly what the merge rule preserves; a resolved file is typically a
handful of ranges and a few inserted lines. And a reference has one
property restated bytes could never have: **forgetting needs no new rule
here.** A `keep` quotes nothing, so there is nothing for a redaction to
chase — a forgotten item referenced by a resolution simply shows its marker
wherever the resolution places it, and 0014's union rule reaches through
untouched. A resolution that restated content would have been a new quoting
surface for every redaction to hunt, forever.

## What the reader does now

Content at any revision becomes one recursive rule with no algorithm in it:

- a file created here is its payload;
- a file edited on one line of history is the parent's state with the
  document's operations applied — 0007's arithmetic;
- a file at a merge whose parents agree is that agreed state;
- a file at a merge whose parents differ is its resolution: fetch each
  `keep`'s items from the document it names, splice the inserts,
  concatenate, and `shasum` the result against the `result` line.

Each step is something a person can do by hand and check by hand, which
closes the last gap in the claim 0030's review made half-true. It is also a
floor under every implementation: replay across an arbitrarily merge-heavy
history requires resolving references, not running a CRDT. And it is a
performance floor the perf work has been fighting toward from the other
side — materialisation can stop at the nearest resolution instead of
walking to the root, because a resolution *is* the file, stated.

## What the walk does with a resolution

The event-graph merge still exists, for previewing uncommitted concurrency
and for merging branches that reach across a recorded merge. When the walk
crosses a resolution it takes it as what it is — the recorded truth of that
file at that revision:

- an item the resolution does not keep is dead there, exactly as a delete;
- items the resolution inserts are its own, named `(R, i)` where `R` is the
  resolution document's digest;
- items it keeps survive **under their own names**, which is what lets a
  concurrent branch's edits to those same items merge normally instead of
  colliding with copies.

The resolution's sequence is authoritative for the state at its own
revision; concurrent work anchors into it by the item identities it
preserved. Holding the walk to that — and holding the conformance suite's
reference implementation to the same answer — is the implementation
obligation this decision creates, and the property tests over walk orders
extend to graphs containing resolutions.

## The tool-less merge

Worth spelling out, because it converts the impossible to the ordinary. A
person with two heads and no tool reads both sides, decides what the file
should say, and writes a resolution: `keep` lines counted out of documents
they can open and read, `+` lines for what they wrote themselves, a
`result` from `shasum` on the file they assembled, and a revision document
with two `parent` lines naming it. Every ingredient is an editor and a
checksum. Before this decision the same person could not legally record a
merge at all — not laboriously, not carefully, at all.

## Rejected alternatives

**Restating content**, in either spelling. Above: duplication at the next
merge across, and a new quoting surface for forgetting.

**Keeping the status quo and documenting the algorithm harder.** A
specification of Fugue-over-event-graphs is a fine thing to publish and no
answer here: the mission's reader has `shasum` and patience, not a CRDT
implementation, and 0007's own conformance suite exists because two careful
implementations of this class of algorithm can disagree in ways that take
randomised search to find.

**Resolutions for every file, agreeing parents included.** Uniformity at
the price of restating the ordinary case; where parents agree there is
nothing to resolve, and a mandatory no-op document is the snapshot habit
0007 refused, sneaking back in a new uniform.

**A resolution as tree-level fact rather than content.** The tree already
has its merge rules (0008) and they are cheap and total; it is content
whose merge was expensive to interpret. The tree facts stay as they are.

**Deferring until someone asks.** The window does not defer with it: this
is a breaking change, 0.2.0 is unpublished, and 0021 named the moment such
decisions become impossible. It is also the change 0031 exists to serve.

## Consequences

- `format` gains the resolution document: same preamble, `result` header,
  and a body of `keep <digest> <first> <count>` stanzas and bare `insert`
  stanzas in file order — parsed as strictly as everything else, refused
  in a document that also states positions, and claiming `historica-v3`.
- A merge revision must name a resolution for every file whose parents'
  states differ, and may not name one anywhere else; `check` holds both
  directions, and holds every reference to a document and range that
  exist.
- `record --merge` writes resolutions: the folder's final state, aligned
  against the surviving items of the proposed merge, emitted as maximal
  `keep` runs and fresh inserts. The `--merge` refusals — standing
  markers, unsettled paths, unaccepted attachments — are unchanged.
- `Store::content` and replay follow references instead of running the
  walk wherever a resolution is recorded; revisions recorded before v3
  read exactly as they did, walk included, forever.
- The conformance suite and the walk-order property tests extend to
  histories containing resolutions, held to the reference implementation
  as ever.
- The corpus gains a merged history whose merge is a resolution — the
  first corpus a person can replay through a merge by hand — and the
  invalid spellings that pin the grammar.
- comparison.md's "Merge is deterministic across implementations" row gets
  a stronger footing: recorded merges are deterministic by *reference*,
  not by algorithm agreement.

## Deferred

**Resolutions outside merges.** A single-parent revision stating its file
by reference — a "rebase by hand", a squash — has uses, and the grammar
would carry it, but every use is a history-rewriting feature this project
has not decided, so the parser refuses it until one is.

**Binary files at a merge.** Unchanged by this decision: 0008 makes two
concurrent `bytes` a divergence, 0028 makes accepting one explicit, and a
payload needs no resolution grammar because a payload has no items.

**The walk's long-term role.** If resolutions prove universal in practice,
the walk shrinks to a proposal engine and the conformance suite shrinks
with it. Nothing forces that question yet, and the walk earns its keep
previewing every merge a person is still deciding about.

## Since

This decision gave `operations/` a second grammar under the same suffix, and
that is a change to what every consumer of an `edit` digest is asking. Three
of them were still asking the older, narrower question, and each failed in the
same shape: a document the store was holding perfectly well came back as
`None`, and the branch that handles `None` said something untrue about it.

**`receive` dropped resolutions on the floor.** Decision
[0029](0029-receiving-another-store.md) plans a transfer by asking each store
what it holds, and it asked with `Store::operations`, which answers about the
first grammar only. A merge's resolution was therefore planned as neither a
document nor a payload, and never copied. The receiving store reported
success, reported nothing left to receive on the next run, and could not read
the head it had just been given — `check --complete` caught it and nothing in
the transfer path did. `export` had the same question to answer and answered
it correctly, because it was written after this decision; `receive` was
written before it and was never swept.

**`show` accused the store of missing a file that was sitting there.** The
command exists to print what is stored, byte for byte, and a merge is where a
person most wants that. It asked `Store::operation` and reported the resolution
as undelivered.

**`forget` could not reach a resolution.** Decision
[0014](0014-forgetting.md)'s stand-in is written in the operation grammar: a
`forgets` line, and a marker standing where each destroyed item's text stood.
A resolution had neither. Lines a merge only *kept* were forgotten where they
were written all along — the `keep` meets the stand-in, and the shape 0014
preserves is what makes that work — but text a person typed while resolving
exists only as `insert` items in the resolution. That was a real hole in
0014's promise rather than a missing branch, and it turned out to be wider
than it looked, because a resolution cannot reorder what it keeps and so
restates any run the person moves. Decision
[0050](0050-forgetting-a-merges-own-text.md) closes it, additively and under
the same preamble.

The shared cause is that a caller could ask half the question without saying
so. `Store::body` and `Store::bodies` are the whole question — one digest and
the directory — and `Store::operation`, `Store::resolution`,
`Store::operations` and `Store::resolutions` are now for the caller that has
already established which grammar it is holding.

**A `keep` of a name two concurrent revisions share.** Found by 0007's
conformance suite (seed `0x8cca01c9b8940881`), and a consequence of a naming
choice this decision made without seeing its edge: a `keep` quotes the
*document* half of an item's name, and 0007 derives item identity from the
*revision* precisely because two concurrent revisions can record one
byte-identical document. Where that happens — two replicas concurrently
inserting the same line, in the found case an empty one — two distinct items
stand under one `(document, ordinal)` name, and a resolution keeping both can
only spell that as the same `keep` twice. The by-hand reading was never
ambiguous: assembly copies each `keep`'s text, so the recorded file was always
right. What diverged was identity. The walk resolved every occurrence of a
name to the same element — the first in the author's view — and the suite's
reference replica to whichever node it happened to apply first, so each
architecture dropped an element the author kept, dropped *different* ones, and
read one history in two orders. The rule both now implement: each `keep`
occurrence consumes the next element still standing under its name, in view
order, so the walk keeps as many elements as the resolution assembles items —
and a `keep` of a name beyond the elements standing under it is refused as the
unknown reference it is. The counterexample is pinned in
`tests/conformance.rs` and, by hand, beside the walk's own tests in
`src/merge.rs`.

**A merge whose parents agree because they did the same thing.** Found in a
synced library, where two devices each applied one edit to a configuration
file and the merge joining them stated nothing, as the rule above allows. The
rule read the file right at every revision. The walk did not: the two sides'
inserts are concurrent events to it, so it kept both copies, and the first
revision after the merge to delete one of those lines was refused as quoting
the wrong item, from then on wherever the walk was asked, which a sync merging
any later divergence of that file always asks. That was the obligation stated
under "What the walk does with a resolution", left unmet for the merge that
states none. The walk now reads such a merge as stating the resolution it
would have been shown: where the walk's view at a merge whose parents agree is
not the agreed state, `merged_content_of` hands the walk the resolution
keeping the first copy of each name (the one a `keep` takes) and dropping the
rest. Merges where one side's statements about the file all lie in the other's
past are passed without a look, since the walk cannot meet anything twice
there. Nothing is written: stores recorded before this read the same by the
rule, and now by the walk too. Pinned in `tests/agreed.rs`.

**Every walk reads it so, and only by keeping.** The same reading reached only
`merged_content_of`, and three other walks met the merge raw. `check` read the
later revision as quoting the wrong item and called the store corrupt, which
converting a git history does wherever two branches regenerated one file.
`forget` named a line by its own walk and destroyed another item than the one
a person sees. And `merge` drew conflict markers between the two copies, which
`record --merge` then took as content, because a file the parents agree on is
never asked for markers. Now one function, `agreed_resolutions`, settles each
such merge, and the reader, `check` and `forget` all walk what it settles:

- **A merge that states a delta**, as a merge whose parents agree may, keeps
  it. It stands, for the walk, on a revision of its own that settles its
  parents, so the delta is read against the agreed state its positions were
  counted in, and its items keep their names.
- **The merge `historica merge` is about to propose** is settled the same
  way, as a merge of the heads that nobody has recorded yet, and
  `Store::proposed_content_of` draws only the contests that merge still has
  to settle. Where the heads agree there are none, and a contest a head has
  already seen both sides of was settled by the merge that joined them.
- **Settling only keeps, by name.** The walk is read as settled only where
  dropping each second copy of a name the two sides share reaches the agreed
  state. A resolution that inserted would name items by a revision no
  forgetting can reach (0014), and the simulation found one handing a
  forgotten line back. One that kept a line by text, where two sides hold it
  under two names, leaves the forgetting of the other name unable to reach
  the copy kept. Those merges are read as they always were, and the question
  of what *agree* means for two names stays with
  [the task](../tasks/closed/a-merge-agrees-by-text.md).

`check` has no rule to ask, so for it two parents agree where the walk
through each reads the same text.

**Agreement is holding the same items.** The question left with the task:
what *agree* means where two sides hold one text under two names, and where a
forgetting has taken the text away. Found by the simulation three ways, and by
converting a git history, where two branches regenerating one file make the
same edit in two documents. Two answers were on the table: agreement is
identity, the same items in the same order, or it stays text and the walk
learns to read it. Text was tried first, because it is what this tool had
been writing, and the simulation refused it. A forgotten line has no text
(0014), so whether two sides agree by text is a fact about the stand-ins a
replica holds: two replicas read one merge two ways. And a merge that states
nothing is not always one whose parents agreed. An abandoned merge states
nothing over parents that differ, and a forgetting made it read as agreeing.

- **The parents agree where they hold the same items in the same order**, by
  the name this decision gives an item: the document that minted it and its
  ordinal there. A name is what no forgetting changes and what the walk
  orders by. There the merge states nothing, or a delta, and is refused a
  resolution. Anywhere else it owes one, and `record` writes it. One case
  needs no names: where one side has seen everything the other said of the
  file and they hold the same lines, the walk meets nothing twice and reads
  what that side holds, so the merge states nothing, as it always did.
- **One text under two names is a disagreement a resolution settles.** The
  same edit made in two documents: one side records it in a step, the other
  in two, or one side was amended. The resolution only keeps, and says which
  copy of each line stands. `merge` draws nothing contested for it and lays
  down the lines both sides hold; the person resolving has nothing to do.
  The cost is a resolution where a merge used to state nothing.
- **So is a line neither side's copy of which stands.** Of two lines alike,
  each side deletes the one the other keeps: both hold one, and the walk
  holds neither, because a deleted item stays deleted. A merge stating
  nothing there was read as that line by the rule and as an empty file by
  the walk. Its resolution mints the line as the merge's own.
- **The same edit in the same document is still agreement.** Two devices
  applying one edit record one byte-identical document, and its items stand
  twice under one name. The merge states nothing, as before, and the walk
  keeps the first copy of each.
- **A merge already written is read as it was.** One that states nothing
  where its parents hold one text under two names — what this tool wrote
  until now, and what a hand may write — is still valid and still read by
  the rule as the state both hold. The walk keeps one copy of each line
  there, the first parent's where it stands, where neither side's line is
  forgotten. Where one is, the walk cannot tell that merge from an abandoned
  one and reads both copies, as it did before; converting again, or merging
  again, writes the resolution that says which stands.
- **`check` asks what `record` asked.** A merge is refused a resolution only
  where `record` would have stated nothing, and is said to owe one only
  where its parents differ in what can still be read: in how many lines they
  hold, or in a line neither has forgotten. So a forgetting on each side of
  a merge that resolved them no longer makes its resolution a fault.
- **One question, asked once.** `record --merge`, `merge` and `check` ask
  `Store::agreed_content_of`, so a marker `merge` draws is refused by the
  `record` that would otherwise take it as content.

Two faults stood behind this one, in merges that do state a resolution, and
both are the same sentence from above: a resolution cannot reorder what it
keeps. Where two revisions recorded one byte-identical document and a
resolution kept the second copy of one line and not of another, the `keep`s
named items the walk takes in another order; `diff::resolve` now restates such
a line, as it restates a line a person moved. And `carry` restated a merge
verbatim onto a reworded parent, whose items are minted again under the new
revision's name (0007): where both sides wrote at one place, the tie between
them could break the other way, and the resolution kept its lines in an order
the walk no longer read. `carry` now walks the merge it is about to write and
refuses it, as a merge above moved content
([0059](0059-carrying-a-descendant-across.md)), where the walk does not read
what the merge stated. Renumbering such a resolution rather than refusing it
is still the work 0059 deferred.
