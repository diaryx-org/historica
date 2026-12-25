# What recording does not take: one rule to a file, and this file states none.
# A rule is a key, a space, and a value. `skip <path>` names one file and
# `skip <path>/` everything under a directory; `skip-name <name>` matches a
# file's own name at any depth and `skip-name <name>/` a directory's, where
# `*` stands for any run of characters within the one name. A `#` line says
# nothing.
#
# `private` and `private-name` say the same things and are not written into an
# `export`, which is the only copy this design builds smaller than the store.
# A path covered both privately and shared is named in the copy anyway, and
# `check` reports it.
#
# The filename is a label for whoever opens this folder; the rule is what the
# file holds. Delete a file to drop its rule, and note that a store you receive
# from can hand it back, because a copy cannot tell a rule you deleted from a
# rule it has not seen yet.
