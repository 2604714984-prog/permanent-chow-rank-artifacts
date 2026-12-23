# Lean 4 companion to Paper 1

*The Chow Rank of the Permanent and Rigidity of First-Derivative Covers in Large Orders*

[Paper](https://hexagonmath.org/2612.02828) · [Chinese guide](README_ZH.md) · [Proof map](PROOFS.md) (in Chinese) · [Replay summary](checks.json) · [Index checks](alignment.json)

## Statements to inspect

The ground field has characteristic zero. The factors are homogeneous linear forms in all \(n^2\) cells. They may be mixed, repeated, proportional, dependent or zero, and weights may be zero. In an equality case any nonvanishing required in the conclusion is proved.

The recommended entry is [`Paper1.Paper.statement`](RProduct.lean#L112). It quantifies over the three thresholds before the field, the order and the family, at fixed universe levels. The statement uses ordinary polynomial equality and inclusion of subspaces of coordinate partials.

| Result | Conclusion and entry |
|---|---|
| Theorem 1 | The upper bound \(2^{n-1}\) holds for \(n\ge 2\). [`Paper1.independent_rank`](PAligned.lean#L15) proves the least length for all sufficiently large orders. |
| Theorem 2 | [`Paper1.independent_weights`](PAligned.lean#L23) classifies every expansion of length \(2^{n-1}\) above the same threshold. [`Paper1.Paper.weighted_iff`](RProduct.lean#L80) gives the coefficient formula for **every** bijective sign representation and uniqueness of weights for fixed indexed products. [`Paper1.Paper.recover_slots`](RProduct.lean#L29) works on the selected family alone. |
| Theorem 3 | [`Paper1Check.cover_statement`](PStatements.lean#L72) gives the length bound for first-derivative covers above the cover threshold. At equality the products are nonzero and form a complete sign family, with \(\Delta=\delta=n-1\). [`Paper1.Paper.all_relations`](RProduct.lean#L104) proves that the inclusion of the actual relation spaces is bijective. |
| Section 17(4) | [`Paper1.exact_seven_raw`](PExact.lean#L31) proves that the least length for a second-derivative cover of the order-four permanent is seven. This uses all ordered pairs of cells, including repeated cells. Its proof is independent of all three large-order theorems. |

[`Paper1.aligned`](PAligned.lean#L33) proves the scalar assertions independently of the cover theorem. [`Paper1.paper_one`](PConclusions.lean#L73) uses the cover theorem first. The kernel replay compares their types, including universe parameters. It also checks the separate product formulation via the recorded proof dependencies. The joint type requires \(3\le B\le M=W\). The scalar-first proof takes \(B=N_T\) and \(M=W=\max(N_T,\text{Passage.start})\). [`Paper1Check.thresholds`](PStatements.lean#L52) gives \(16\le N_T\le N_M=N_W\) for the frozen library witnesses. The sufficient scalar thresholds in the two constructions need not coincide.

## Additional proofs

| Lemmas | What to inspect |
|---|---|
| 4 and 8 | [`Paper1.Sampling.independent_tail`](LSampling.lean#L32) and [`Paper1.Sampling.without_replacement_tail`](LSampling.lean#L64) include zero deviation. [`Paper1.Sampling.pinned_mean`](LSampling.lean#L82) accounts for a possible increase of one in the child layer parameter. |
| 13 | [`Paper1.cross_bounds`](LDiagonal.lean#L57) gives the general dimension inequality, both conditional bounds and the fifth-power inclusion for the same subspace. |
| 21 | [`Paper1.Center.even_both`](LCenter.lean#L61) handles both layer centers with the original denominators. [`Paper1.Paper.output_four`](RProduct.lean#L149) checks the numerical trace example separately. |
| 33 | [`Paper1.transposition_influence`](LJohnson.lean#L49) combines the large-slice result with the finite range, using the directed exit rate on the full slice. |
| 81 and 82 | [`Paper1.Paper.diagonal_lower`](LDiagonal.lean#L16) proves the lower bound without the tangent upper bound. [`Paper1.Paper.tangent_dimensions`](LDiagonal.lean#L29) then proves the two equalities, the natural bijection and the joint dimension. |

The [97-item map](PROOFS.md) (in Chinese) distinguishes individual declarations, deductions that use several declarations and checks of hypotheses or proof steps. Some auxiliary facts are proved separately. A link to a result does not imply that the main proof invokes that particular declaration.

## Evidence and scope

The verification used Lean and Mathlib 4.36.0. A clean build and [first replay](clean-baseline.json) covered 660 frozen modules and 96 supplementary modules. Four more modules were compiled against those fresh outputs (100 supplementary modules in all). The [combined replay](replay.txt.gz) covered all 760 modules. It checked 17,094 project declarations. The 40 compiler-generated helpers recorded separately are unreachable from all 628 public supplemental theorems and the audited primary statements. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The source check also rejects proof placeholders, custom axiom declarations and native decision shortcuts.

The index contains 997 source references to 874 distinct replayed declarations. The English proof was compared with the formal statements by reading it. The kernel checks the formal proofs. Neither the English text nor the references, compiler or all external libraries were independently certified by this run.

There is no explicit numerical cutoff here. The companion paper on orders 3 through 10 is outside this package. The two papers together still leave the range \(11\le n<N_M\) for the general exact rank formula. The order-four minimum above concerns a derivative cover. This package makes no claim about border rank or positive characteristic.

## Reproduction

Use Python 3.9 or later, Git, elan and the pinned Lean toolchain. Start in this supplement directory. For a fresh installation, fetch the locked dependencies and Mathlib cache first.

```sh
cd ../lean4_exit1
lake exe cache get
cd ../paper1_supplement
python -I -B verify.py --jobs 7
python -I -B check_index.py --lean-only
```

[verify.py](verify.py) compiles from source and replays the project in an isolated workspace. Use `--work-dir <dir>` to choose its parent. [check_index.py](check_index.py) reads the archived evidence. In Lean-only mode it needs just the two sibling directories. With the entire archive extracted, run the following commands from the supplement directory.

```sh
python -I -B check_index.py
python -I -B ../../../scripts/paper1_order_four/order_four.py
```

Use `--manuscript-dir <path>` with the index checker for an alternate manuscript location. The separate integer calculation over the rationals tests the seven-term construction. The lower bound over every characteristic-zero field is proved in Lean.
