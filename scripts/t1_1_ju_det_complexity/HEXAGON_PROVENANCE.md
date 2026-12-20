# Provenance and Submission Metadata — Exact Determinantal Complexity of Universal Sums of Products of Linear Forms

- **Title**: Exact Determinantal Complexity of Universal Sums of Products of Linear Forms
- **Author**: Rongyu Xu
- **Affiliation**: Johns Hopkins University, Baltimore, MD 21218, USA
- **Email**: `rxu37@jh.edu`
- **ORCID**: `0009-0000-1463-0386`
- **Date**: 20 December 2026
- **License**: `CC BY 4.0`
- **MSC2020**: `68Q17` (Primary); `14N07, 15A15, 05B35` (Secondary)
- **Keywords**: determinantal complexity, symmetric determinantal complexity, Pfaffian complexity, Chow decomposition, linear matroid, Rado theorem, permanent

## Provenance Statement (B+C Standard)

> This work was conceived, directed, and organized by the author, with OpenAI Codex and Google Gemini serving as research assistants for technical exploration, verification scripting, and copy-editing. All mathematical claims, proofs, and computational certificates were independently verified by the author, who takes full responsibility for the manuscript and its disclosures. The companion standalone exact verification script (`anc/verify_ju_det_complexity.py`) is bundled with the source archive and mirrored upon release at https://github.com/2604714984-prog/permanent-chow-rank-artifacts.

## Proof and Computational Verification Boundary

- All mathematical proofs in `PAPER_T1_1_JU_DET_COMPLEXITY.tex` are computer-free and self-contained modulo Rado's independent-transversal theorem (1942), the Pl\"ucker degree $\deg \mathrm{Gr}(2,6)=14$, and Alper--Bogart--Velasco's Corollary 1.4 (`arXiv:1505.02205`, $\operatorname{dc}_K(\operatorname{perm}_3)=7$ when $\operatorname{char}(K) \neq 2$).
- No Lean 4 formalization is claimed or bundled with this manuscript.
- As an optional exact reproducibility cross-check, `anc/verify_ju_det_complexity.py` runs offline using pure Python standard-library exact integer and rational arithmetic (`python -I -B -S` and `python -O -I -B -S`), verifying all explicit matrix identities symbolically over $\mathbb{Z}[X]$ / $\mathbb{Q}[X]$ (including the $6 \times 6$ zero-inverse Pfaffian congruence in all 15 indeterminates) plus exact numeric matrix-congruence spot-checks for $8 \times 8$ over $\mathbb{Q}$ and $6 \times 6$ over $\mathbb{F}_2$.
- **Peer review status**: This manuscript has not undergone external journal peer review.

## Locked Artifact Hashes (2026-12-20)

| File | Bytes | SHA-256 |
|---|---:|---|
| `PAPER_T1_1_JU_DET_COMPLEXITY.tex` | `93,746` | `a5cd652bccfcac0037b7bde156b105e41209272312ba79fe8ec88b357ad12a83` |
| `HEXAGON_PAPER_T1_1_JU_DET_COMPLEXITY.pdf` (`21` pp) | `553,322` | `35556c6c8945d25efa472c583d06fa06ce8e7dfbb55262764e113ae9aa0353e2` |
| `anc/verify_ju_det_complexity.py` | `34,253` | `1f1862318ccdd145b6bddaebb0e7e443a78f10f27009e948df898bcea01a8072` |
| `CERTIFICATE_OUTPUT.txt` | `1,485` | `d5cc1c30c8878c41ba478c31637e11143ac7f12aad3c2216a12c87108681cc47` |
