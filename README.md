# Graceful permutations with prescribed endpoints and zero-rotatable equal-legged spiders

**Contributor and responsible maintainer:** Nai Yuming.

This repository contains a Lean 4 formalization of two mathematical results in graph labelling, with explicit finite certificates and complete inductive arguments. It accompanies the preprint of the same title, dated 26 December 2026.

## Mathematical statements

**Prescribed endpoints (Gvozdjak's conjecture).** A graceful permutation of order $n$ is a permutation of the labels 0 through $n-1$ whose consecutive absolute differences are a permutation of 1 through $n-1$. For $n\ge 2$, let $q=\lfloor n/2\rfloor$. Such a permutation with first entry $a$ and last entry $b$, where $0\le a,b<n$, exists precisely when
```
a-b ≡ q (mod 2),
1 ≤ |a-b| ≤ q,
q ≤ a+b ≤ 2$n-1$-q.
```
Order one is included separately: its only admissible endpoints are (0,0).
The theorem is also checked in the one-based endpoint convention of Gvozdjak's 2004 thesis.

**Equal-legged spiders.** A spider with $k\ge 1$ legs each of length $t\ge 1$ has $kt+1$ vertices and $kt$ edges. Every prescribed vertex can be labelled zero in a graceful labelling; the vertex labels biject onto 0 through $kt$, and the absolute differences on the actual edges biject onto 1 through $kt$. Any number of new leaves can be attached at such a prescribed vertex while preserving a graceful labelling with that vertex labelled zero.

These are not claims about all trees or all spiders with unequal leg lengths.

## Main theorem declarations

| Lean declaration | Meaning |
|---|---|
| `Gvozdjak.endpoint_classification` | Full iff in the zero-based convention |
| `Gvozdjak.thesis_endpoint_classification` | Full iff in the original one-based endpoint convention |
| `SpiderFormal.equal_legged_spider_zero_rotatable` | Zero-rotatability for all equal-legged spiders |
| `SpiderFormal.zero_rotatable_spider_attach_leaves` | The attached-leaf corollary |

The proof is for arbitrary parameters, not a claim extrapolated from tests. `Seeds.lean` supplies 771 explicit ordered endpoint witnesses through order 20; the remaining cases are proved by strong induction. `Challenge.lean` is the short independent statement file for Comparator. Its four deliberate `sorry` holes are **only** the benchmark statements to be proved by `Solution.lean`; no such hole is part of the solution dependency graph.

## Build and audit

Install [Lean](https://lean-lang.org/install/) through elan and run the pinned toolchain from `lean-toolchain`:

```sh
lake build
lake env lean Main.lean
```

To compare the independent formal statements against the actual proof, use a clean checkout with bubblewrap installed on Linux and run:

```sh
lake comparator --config comparator.json --paranoid
```

See [ProofMap.md](ProofMap.md) for the manuscript-to-code map and [formalization.yaml](formalization.yaml) for detailed provenance, sources, and limitations. The earlier Lean 4.19.0 version was verified with `--trust=0`. This repository ports it to the current module-system toolchain specified here. Formal proof checking is not peer review or a certificate of novelty. The mathematical algorithm's time complexity and equivalence to the original Python program are not formally verified.

## Local verification result

The Lean 4.37.1 port built successfully. An independent clean-copy local
Comparator run returned `accepted`; all four formal statements matched,
the axiom check passed, and both the Lean default kernel and NanoDa accepted
the proof. The container prevented starting Comparator's inner sandbox, so
the local comparison was a diagnostic without that inner sandbox. No Palomar
registration or official verification is claimed.
See [verification/](verification/) for the results.

## AI provenance

OpenAI ChatGPT and a multi-agent AI workflow were used substantially for editing the supplied mathematics draft, constructing and checking the Lean proofs, and preparing this repository. The human review of the full mathematical proof is not claimed to be complete. Independent human review, citation checking and scrutiny of the formal statements are encouraged.

## Licence

The Lean proof source and repository tooling are MIT-licensed, as authorized by the contributor; see [LICENSE](LICENSE). Cited external papers, theses and prior work remain under their respective licences.
