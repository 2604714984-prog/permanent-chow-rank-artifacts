# Reproducibility & Verification Instructions — *Super-Exponential Border Chow Rank of Inversion-Weighted $q$-Permanents over Arbitrary Fields*

This archive contains the standalone manuscript (`amsart`, 15 pages, 19 references) together with its zero-floating-point exact algebraic companion verifier.

## Contents

- `PAPER_T1_2_QUANTUM_QPERM_SUPEREXP.tex` — Complete LaTeX source (`amsart`, 15 pages, 0 errors, 0 pdflatex warnings).
- `PAPER_T1_2_QUANTUM_QPERM_SUPEREXP.pdf` — Compiled PDF (pdfLaTeX, 3 passes).
- `anc/verify_quantum_qperm.py` — Standalone pure-Python exact algebraic verifier (zero third-party packages, zero floating-point arithmetic, zero `assert` statements; identical execution under `-I -B -S` and `-O -I -B -S`).
- `CERTIFICATE_OUTPUT.txt` — Exact stdout transcript (`558` bytes, SHA-256 `eaf795d11a1aa89f237c931c96d9d06bc36957efd291742b340fda10da8295d8`).
- `HEXAGON_PROVENANCE.md` — Provenance, authorship, and AI-assistance disclosure.

## Offline Reproduction

### 1. Exact Algebraic Script Replay

Requires Python 3.10+ (standard library only; no network access or third-party packages):

```bash
python -I -B -S anc/verify_quantum_qperm.py
python -O -I -B -S anc/verify_quantum_qperm.py
```

Both invocations exit with code `0`, empty stderr, and byte-identical `558`-byte stdout matching `CERTIFICATE_OUTPUT.txt` (SHA-256 `eaf795d11a1aa89f237c931c96d9d06bc36957efd291742b340fda10da8295d8`), ending with `ALL_CHECKS_PASSED: TRUE`.

### 2. LaTeX Compilation

```bash
pdflatex -interaction=nonstopmode PAPER_T1_2_QUANTUM_QPERM_SUPEREXP.tex
pdflatex -interaction=nonstopmode PAPER_T1_2_QUANTUM_QPERM_SUPEREXP.tex
pdflatex -interaction=nonstopmode PAPER_T1_2_QUANTUM_QPERM_SUPEREXP.tex
```

## File Digests (SHA-256 · v2 · 2026-12-23)

- `PAPER_T1_2_QUANTUM_QPERM_SUPEREXP.tex`: `e3787f2f9cf343e386565ff42252cdc1a1139ce1ecec16ed8d9085dbbab7e0ff` (`71,878` bytes)
- `PAPER_T1_2_QUANTUM_QPERM_SUPEREXP.pdf` (`15` pp): `75dd0fd78d52113984c72828c7377be5673df694e1937e2217bd806c77ed837c` (`528,457` bytes)
- `anc/verify_quantum_qperm.py`: `073fa9cab9aad59ccf14dee6e104681772bd7f509a4fc1ee3373873f07f3a093` (`35,380` bytes)
- `CERTIFICATE_OUTPUT.txt`: `eaf795d11a1aa89f237c931c96d9d06bc36957efd291742b340fda10da8295d8` (`558` bytes)
