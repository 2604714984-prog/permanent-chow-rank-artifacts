# Provenance & Authorship Disclosure — *An Explicit, Asymptotically Sharp Lower Bound for the Chow Rank of the Permanent* (v2)

- **Title**: *An Explicit, Asymptotically Sharp Lower Bound for the Chow Rank of the Permanent*
- **Author**: Rongyu Xu (Johns Hopkins University, `rxu37@jh.edu`, ORCID `0009-0000-1463-0386`)
- **Hexagon Preprint**: [`hexagon:2612.03650`](https://hexagonmath.org/2612.03650) (`v2`, 41 pages)
- **License**: CC BY 4.0

## Authorship & Provenance Statement

The author conceived and formulated this work, established the mathematical objectives and theorem scope, directed the proof strategy, formalization boundaries, and revision decisions throughout, reviewed all proofs and deterministic verification outputs, and holds sole authorship and full scientific responsibility for the manuscript and its disclosures. Within this author-directed program, OpenAI Codex and Google Gemini were used as subordinate assistants for exploratory computations, Lean 4 formalization support, verification scripting, and exposition editing; all proofs and the standalone exact-rational script (`verify_explicit_alln_certificate.py`) are self-contained and require no AI invocation to verify.

## Proof, Lean 4, and Script Verification Boundary

- **Theorems 1 and 2**: Proved analytically in the manuscript with finite-range rational inequalities certified deterministically in zero-floating-point arithmetic by `verify_explicit_alln_certificate.py`.
- **Lean 4 libraries** (`lean4/paper5_alln_warmup/` and `lean4/paper5_alln_core/`, `237` `.lean` files total): Verify the explicit inequalities of warm-up Theorem 3 ($\operatorname{chow}_K(P_n) \ge D_n$, $2D_n^2 \ge G_n^2$, $\operatorname{chow}_K(P_6) = 32$, excluding its Stirling asymptotic) together with a partial analytic and rational core (`0` `sorry`, standard axioms only).
- **Peer review status**: This manuscript has not undergone external journal peer review.

## Locked Artifact Hashes (v2 · 2026-12-23)

| File | Bytes | SHA-256 |
|---|---:|---|
| `PAPER5_EXPLICIT_ALLN_CHOW_RANK_V2.tex` | `164,627` | `efba84d4e87e0f55fd81dd8ab9624a90342c532cdc6896d90ae95437e2f7a7d2` |
| `PAPER5_EXPLICIT_ALLN_CHOW_RANK_V2.pdf` (`41` pp) | `682,852` | `48eaa7ee092d2f2b1c5e44237b1eb780dcd99a33cbe3d2caf7ef7b08c67681ba` |
| `verify_explicit_alln_certificate.py` | `71,167` | `8bf5d125dd7fce2304171ac3b9073eec6243281dec47ccdd80d818010e686271` |
| `CERTIFICATE_OUTPUT.txt` | `14,135` | `e7a24202993117664f66e098242369b2608aad81a148694f1ff9dffef472ce7e` |
