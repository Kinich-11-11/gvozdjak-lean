# Verification

The initial development was verified using Lean 4.19.0, and this module-system
port was rebuilt with Lean 4.37.1. The final Solution's four theorem axiom
dependencies were checked using `lake env lean --trust=0 Main.lean`; the
verbatim output is in `lean-trust0.txt`.

The library and two comparison targets were built with the pinned Lake
configuration. Challenge uses deliberate benchmark holes and is not imported
by Solution. No additional axioms or proof placeholders are in the Solution
dependency graph.

This is a local proof check, not a published Palomar registration or human
peer review.


A clean-copy local Comparator run with Lean 4.37.1 returned
`judgement: accepted`: both independent statement and solution
modules built and exported, all four target theorem statements matched,
the permitted-axiom check succeeded, and both Lean's default kernel and
NanoDa accepted the exported proofs. The normal Comparator inner sandbox
cannot start in the present restricted container, so this reproducibility
check used the documented no-inner-sandbox diagnostic option. The official
Palomar verification and registration are not claimed. See
`comparator-local-summary.json` for the observed outcomes.
