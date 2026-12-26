# Proof map: manuscript → Lean 4 modules

| Mathematical obligation | Lean declaration(s) | File |
| --- | --- | --- |
| Exact permutation and endpoint semantics | Graceful, HasEndpoints, Admissible | Core.lean |
| Original one-based conditions | thesis_criterion_iff, thesis_endpoint_classification | Statement.lean, Main.lean |
| Necessity: midpoint bound, parity, distinct endpoints | chain_bound, chain_parity, totals, endpoint_necessity | Necessity.lean |
| Alternating-rank lemma, including midpoint and exceptional recursive split | rank_zero, rank_flip, rank_join, rank_middle, rank_exists | Rank.lean |
| Actual lists of labels on two extreme intervals | wide_rank_path, outer_rank_path_shifted | RankLists.lean, OuterRank.lean |
| Ordinary graceful path with any first label | ordinary_first_fun, ordinary_first | RankOrdinary.lean |
| All small admissible endpoint pairs (order ≤20) | finite_base | Seeds.lean |
| Symmetry, translated residuals, seam identity | endpoints_reverse, endpoints_reflect, translated_path, diffs_append_seam | Glue.lean |
| Direct prefix and A,O,C branch arithmetic | lowDirect, highDirect, highBoundary, genericLow, genericHigh | BranchA.lean |
| Exact conversion from signed to natural labels and admissibility | admissNat_iff, gap_of_signed | BranchABridge.lean |
| Six four-piece arithmetic branches, including every seam and subproblem bound | L3_checked, L2_checked, L1_checked, H1_checked, H3_checked, H2_checked | BranchB.lean |
| Exhaustion of normalized cases, well-founded induction to smaller order | normalized_certified_cases, endpoint_sufficiency_from_assemblies | Induction.lean |
| Real direct and triple permutation assembly | assembleDirectInt, assembleTripleInt | AssembleA.lean |
| Real four-piece permutation assembly | assemble_checked | AssembleB.lean |
| Unconditional main iff | endpoint_sufficiency, endpoint_classification | Sufficiency.lean |
| Arbitrary chosen zero-rank and center slack in the outer path | spider_outer_rank, spider_outer_low | SpiderOuter.lean |
| Repeated-copy insertion arithmetic and bijections of actual edge weights | actual_vertex_surj, actual_vertex_injective, edge_value_surj, edge_value_injective | SpiderArithmetic.lean |
| Actual edge incidence and labels in two-leg spine plus extra legs | conditional_graceful_spider | SpiderFormal.lean |
| Standard coordinate-graph representation and graceful label specification | BasicVertex, BasicEdge, basicEndpoints, GracefulSpider | SpiderSpec.lean |
| Center, noncenter, and single-leg cases | spider_center_zero, zero_noncenter, spider_one_zero | SpiderCenter.lean, SpiderOrdinary.lean, SpiderOne.lean |
| Exact arbitrary-vertex zero-rotatability and extra-leaf corollary | equal_legged_spider_zero_rotatable, zero_rotatable_spider_attach_leaves | SpiderTheorem.lean, SpiderLeaves.lean |

The procedure uses actual `List.Perm` (multiset permutation) for path labels
and differences and explicit range/injectivity/surjectivity for spider graph
vertex labels and edge differences. The finite verification covers endpoint
pairs only up to order 20; the unbounded statements follow from the Lean
proofs, not from extrapolation.
