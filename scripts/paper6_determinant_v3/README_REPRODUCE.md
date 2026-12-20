# Reproducibility & Verification Instructions — *The Chow Rank of the Determinant Exceeds $2^{n-1}$* (Journal Edition)

This archive contains the standalone, isolated journal edition (`amsart`) of *The Chow Rank of the Determinant Exceeds $2^{n-1}$* together with its zero-floating-point companion verification script.

## Contents

- `PAPER_V2_DET_CHOW_RANK.tex` — Complete LaTeX source (`amsart`, 26 pages, 17 references).
- `HEXAGON_PAPER_V2_DET_CHOW_RANK.pdf` — Compiled PDF (pdfLaTeX, 3 passes, 0 errors, 0 Overfull/Underfull warnings).
- `anc/verify_det_chow_rank.py` — Standalone pure-Python exact algebraic verifier (zero third-party packages, zero floating-point arithmetic, zero `assert` statements; AST self-check enforced at runtime).
- `CERTIFICATE_OUTPUT.txt` — Exact stdout transcript produced by `anc/verify_det_chow_rank.py` (`871` bytes, SHA-256 `0366e3379f8a3904b17b0a6ce3dab90ce225dc2e67ca02ba6b20f957618fa501`).
- `HEXAGON_PROVENANCE.md` — Provenance, authorship, and AI-assistance disclosure.

## Offline Reproduction

### 1. Exact Algebraic Script Replay

Requires Python 3.10+ (standard library only; no network access or external packages):

```bash
python -I -B -S anc/verify_det_chow_rank.py
python -O -I -B -S anc/verify_det_chow_rank.py
```

Both invocations exit with code `0`, empty stderr, and byte-identical `871`-byte stdout matching `CERTIFICATE_OUTPUT.txt` (SHA-256 `0366e3379f8a3904b17b0a6ce3dab90ce225dc2e67ca02ba6b20f957618fa501`), ending with `DET_CHOW_RANK_ALL_EXACT_CHECKS_PASSED`.

### 2. LaTeX Compilation

```bash
pdflatex -interaction=nonstopmode PAPER_V2_DET_CHOW_RANK.tex
pdflatex -interaction=nonstopmode PAPER_V2_DET_CHOW_RANK.tex
pdflatex -interaction=nonstopmode PAPER_V2_DET_CHOW_RANK.tex
```

## File Digests (SHA-256)

- `PAPER_V2_DET_CHOW_RANK.tex`: `31aa09d27b0bce38d681181739419aca15deae478ebb8c1c2b62febae54c4214` (`120,490` bytes)
- `HEXAGON_PAPER_V2_DET_CHOW_RANK.pdf`: `f575d1f4a07338fd92999bef910a608e1562284f55405f1040d0624fa47d1a9c` (`796,313` bytes, 26 pages)
- `anc/verify_det_chow_rank.py`: `a4cf9d2416079d39c19d1319b3f80604a4f044a8ffc9a7138216994404ae8553` (`37,918` bytes)
- `CERTIFICATE_OUTPUT.txt`: `0366e3379f8a3904b17b0a6ce3dab90ce225dc2e67ca02ba6b20f957618fa501` (`871` bytes)
