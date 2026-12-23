# Provenance and Submission Metadata — Exact Determinantal Complexity of Universal Sums of Products of Linear Forms

- **Title**: Exact Determinantal Complexity of Universal Sums of Products of Linear Forms
- **Author**: Rongyu Xu
- **Affiliation**: Johns Hopkins University, Baltimore, MD 21218, USA
- **Email**: `rxu37@jh.edu`
- **ORCID**: `0009-0000-1463-0386`
- **Hexagon Preprint**: [`hexagon:2612.04673`](https://hexagonmath.org/2612.04673) (`v2`, 21 pages, 16 references)
- **License**: `CC BY 4.0`
- **MSC2020**: `68Q17` (Primary); `14N07, 15A15, 05B35` (Secondary)
- **Keywords**: determinantal complexity, symmetric determinantal complexity, Pfaffian complexity, Chow decomposition, linear matroid, Rado theorem, permanent

## Authorship & Provenance Statement

> The author conceived and formulated this work, established the mathematical objectives and theorem scope, directed the proof strategy and revision decisions throughout, reviewed all proofs and deterministic verification outputs, and holds sole authorship and full scientific responsibility for the manuscript and its disclosures. Within this author-directed program, OpenAI Codex and Google Gemini were used as subordinate assistants for exploratory algebra, verification scripting, and exposition editing; all proofs and the optional exact Python script (`anc/verify_ju_det_complexity.py`) are self-contained and require no AI invocation to verify; the script is bundled with the source archive and mirrored at https://github.com/2604714984-prog/permanent-chow-rank-artifacts.

## Proof and Computational Verification Boundary

- All mathematical proofs in `PAPER_T1_1_JU_DET_COMPLEXITY.tex` are computer-free and self-contained modulo Rado's independent-transversal theorem (1942), the Pl\"ucker degree $\deg \mathrm{Gr}(2,6)=14$, and Alper--Bogart--Velasco's Corollary 1.4 (`arXiv:1505.02205`, $\operatorname{dc}_K(\operatorname{perm}_3)=7$ when $\operatorname{char}(K) \neq 2$).
- No Lean 4 formalization is claimed or bundled with this manuscript.
- As an optional exact reproducibility cross-check, `anc/verify_ju_det_complexity.py` runs offline using pure Python standard-library exact integer and rational arithmetic (`python -I -B -S` and `python -O -I -B -S`), verifying all explicit matrix identities symbolically over $\mathbb{Z}[X]$ / $\mathbb{Q}[X]$ (including the $6 \times 6$ zero-inverse Pfaffian congruence in all 15 indeterminates) plus exact numeric matrix-congruence spot-checks for $8 \times 8$ over $\mathbb{Q}$ and $6 \times 6$ over $\mathbb{F}_2$.
- **Peer review status**: This manuscript has not undergone external journal peer review.

## Locked Artifact Hashes (v2 · 2026-12-23)

| File | Bytes | SHA-256 |
|---|---:|---|
| `PAPER_T1_1_JU_DET_COMPLEXITY.tex` | `94,015` | `5c65c2d98084d37996e3c311c2aa90c392a1875d94918feb8ec645562a777727` |
| `PAPER_T1_1_JU_DET_COMPLEXITY.pdf` (`21` pp) | `552,924` | `5c84da94a88f83dd0929f8140c21337696b14ec410e49bc5634731e16a7a7eda` |
| `anc/verify_ju_det_complexity.py` | `34,253` | `1f1862318ccdd145b6bddaebb0e7e443a78f10f27009e948df898bcea01a8072` |
| `CERTIFICATE_OUTPUT.txt` | `1,485` | `d5cc1c30c8878c41ba478c31637e11143ac7f12aad3c2216a12c87108681cc47` |
