# Reproducibility & Verification Instructions — *A Sharp Joint Carlen--Lieb--Loss Inequality for the Permanent and Determinant of Complex Matrices*

This archive contains the standalone manuscript (`amsart`, 18 pages, 20 references) together with its zero-floating-point exact algebraic companion verifier.

## Contents

- `PAPER_T1_3_JOINT_CLL_INEQUALITY.tex` — Complete LaTeX source (`amsart`, 18 pages, 20 references).
- `HEXAGON_PAPER_T1_3_JOINT_CLL_INEQUALITY.pdf` — Compiled PDF (pdfLaTeX, 3 passes, 0 errors, 0 reference/citation warnings).
- `anc/verify_joint_cll.py` — Standalone pure-Python exact algebraic verifier (zero third-party packages, zero floating-point arithmetic, zero `assert` statements; identical execution under `-I -B -S` and `-O -I -B -S`).
- `CERTIFICATE_OUTPUT.txt` — Exact stdout transcript (`523` bytes, SHA-256 `b20a3506cd2f8d9ceb398a47e752a2ed3b1f009a62919664e004a776d2496f9e`).
- `HEXAGON_PROVENANCE.md` — Provenance, authorship, and AI-assistance disclosure.
- `README_REPRODUCE.md` — This file.

## Offline Reproduction

### 1. Exact Algebraic Script Replay

Requires Python 3.10+ (standard library only; no network access or external packages):

```bash
python -I -B -S anc/verify_joint_cll.py
python -O -I -B -S anc/verify_joint_cll.py
```

Both invocations exit with code `0`, empty stderr, and byte-identical `523`-byte stdout matching `CERTIFICATE_OUTPUT.txt` (SHA-256 `b20a3506cd2f8d9ceb398a47e752a2ed3b1f009a62919664e004a776d2496f9e`), ending with `ALL_CHECKS_PASSED: TRUE`.

### 2. LaTeX Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error PAPER_T1_3_JOINT_CLL_INEQUALITY.tex
pdflatex -interaction=nonstopmode -halt-on-error PAPER_T1_3_JOINT_CLL_INEQUALITY.tex
pdflatex -interaction=nonstopmode -halt-on-error PAPER_T1_3_JOINT_CLL_INEQUALITY.tex
```

## File Digests (SHA-256)

- `PAPER_T1_3_JOINT_CLL_INEQUALITY.tex`: `385bceb16fd5691dc322c8419c38e73df3468144ef390444d78e0ad95bfc0217` (`76,993` bytes)
- `HEXAGON_PAPER_T1_3_JOINT_CLL_INEQUALITY.pdf`: `49f203ca3ac7d6e3ddc14d8f41294e54eae4d077a2e59d0957285c9cbb1a8720` (`619,233` bytes, 18 pages)
- `anc/verify_joint_cll.py`: `d7808258e7ee6da8d9dc4de0084080946fbbb6c82b811f80635b9b3fd98de057` (`45,822` bytes)
- `CERTIFICATE_OUTPUT.txt`: `b20a3506cd2f8d9ceb398a47e752a2ed3b1f009a62919664e004a776d2496f9e` (`523` bytes)
