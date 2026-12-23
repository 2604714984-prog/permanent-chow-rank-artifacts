# Reproducibility & Verification Instructions — *An Explicit, Asymptotically Sharp Lower Bound for the Chow Rank of the Permanent* (v2)

This directory contains the cleaned, standalone zero-floating-point Python verification script for v2 of *An Explicit, Asymptotically Sharp Lower Bound for the Chow Rank of the Permanent* (`hexagon:2612.03650`, 41 pages, 8 references). The v1 archive script (`verify_r107_certificate.py`) is retained untouched in [`../paper5_explicit_alln/`](../paper5_explicit_alln/) for historical hash continuity; the v2 script removes internal development tags from stdout/comments while preserving 100% AST-equivalent mathematical logic and arithmetic.

## Contents

- `verify_explicit_alln_certificate.py` — Standalone pure-Python exact-rational certificate (`71,167` bytes, SHA-256 `8bf5d125dd7fce2304171ac3b9073eec6243281dec47ccdd80d818010e686271`; Python 3.10+ standard library only, zero floating-point arithmetic, static AST zero-float guard enforced at runtime).
- `CERTIFICATE_OUTPUT.txt` — Exact Unix LF stdout transcript (`14,135` bytes, SHA-256 `e7a24202993117664f66e098242369b2608aad81a148694f1ff9dffef472ce7e`).
- `HEXAGON_PROVENANCE.md` — Provenance, authorship, and verification-scope disclosure.

## Offline Reproduction

Requires Python 3.10+ with **standard library only** (no network access, external packages, or floating-point arithmetic). Because the script uses explicit `assert` checks and enforces `if not __debug__: raise RuntimeError("Run without -O")`, run **without** `-O`:

```bash
python -I -B -S scripts/paper5_explicit_alln_v2/verify_explicit_alln_certificate.py > run1.txt
```

Expected result (approx. 4–5 minutes on a single modern CPU core):
- Exit code `0`, empty stderr, terminating with `ALL EXACT RATIONAL CERTIFICATES PASSED (Theorems 1 & 2, zero floats)`;
- `run1.txt` is byte-identical (`14,135` bytes, Unix LF) to `CERTIFICATE_OUTPUT.txt` (SHA-256 `e7a24202993117664f66e098242369b2608aad81a148694f1ff9dffef472ce7e`).

## Companion Manuscript & Artifact Digests (SHA-256)

- `PAPER5_EXPLICIT_ALLN_CHOW_RANK_V2.tex`: `efba84d4e87e0f55fd81dd8ab9624a90342c532cdc6896d90ae95437e2f7a7d2` (`164,627` bytes)
- `PAPER5_EXPLICIT_ALLN_CHOW_RANK_V2.pdf` (`41` pp): `48eaa7ee092d2f2b1c5e44237b1eb780dcd99a33cbe3d2caf7ef7b08c67681ba` (`682,852` bytes)
- `verify_explicit_alln_certificate.py`: `8bf5d125dd7fce2304171ac3b9073eec6243281dec47ccdd80d818010e686271` (`71,167` bytes)
- `CERTIFICATE_OUTPUT.txt`: `e7a24202993117664f66e098242369b2608aad81a148694f1ff9dffef472ce7e` (`14,135` bytes)
