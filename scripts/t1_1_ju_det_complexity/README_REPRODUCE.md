# Reproducibility Guide — Exact Determinantal Complexity of Universal Sums of Products of Linear Forms

All mathematical proofs in `PAPER_T1_1_JU_DET_COMPLEXITY.tex` are computer-free. This repository also bundles an optional pure-Python standard-library verification script that independently checks every explicit matrix identity and algebraic spot-check reported in the paper using exact integer and rational arithmetic.

## 1. Compile the Manuscript (3-Pass `pdflatex`)

```bash
pdflatex -interaction=nonstopmode -halt-on-error PAPER_T1_1_JU_DET_COMPLEXITY.tex
pdflatex -interaction=nonstopmode -halt-on-error PAPER_T1_1_JU_DET_COMPLEXITY.tex
pdflatex -interaction=nonstopmode -halt-on-error PAPER_T1_1_JU_DET_COMPLEXITY.tex
```

Expected result: `21` pages, `0` errors, `0` warnings, `0` overfull/underfull boxes, `.aux` fixed point reached.

## 2. Run the Standalone Exact Algebraic Verifier

Requires Python 3.10+ with **standard library only** (zero third-party packages, zero floating-point arithmetic, zero `assert` statements — all checks use explicit `RuntimeError` guards):

```bash
python -I -B -S anc/verify_ju_det_complexity.py > run1.txt
python -O -I -B -S anc/verify_ju_det_complexity.py > run2.txt
```

Expected result:
- Exit code `0` in both modes, terminating with `ALL_CHECKS_PASSED: TRUE`;
- `run1.txt` and `run2.txt` are byte-identical (`1,485` bytes, Unix LF) to `CERTIFICATE_OUTPUT.txt`;
- Expected SHA-256 of stdout / `CERTIFICATE_OUTPUT.txt`:
  `d5cc1c30c8878c41ba478c31637e11143ac7f12aad3c2216a12c87108681cc47`.

### Verified Scope
1. **Full symbolic multivariate polynomial identities** over $\mathbb{Z}[X]$ / $\mathbb{Q}[X]$:
   - Universal path matrices $M_{r,d}$ for $(r,d) \in \{(3,2),(3,3),(3,4),(3,5),(4,2),(4,3)\}$ (including $13 \times 13$ $M_{3,5}$);
   - Cyclic bidiagonal matrices $C_d$ for $2 \le d \le 5$;
   - Symmetric path matrices $S_{r,d}$ for $(r,d) \in \{(2,2),(2,3),(3,2),(3,3)\}$ (including $13 \times 13$ $S_{3,3}$) plus $U U^{-1} = I$;
   - $6 \times 6$ integral alternating matrix $A_6(X)$ expanded over all $15$ matchings of $K_6$ ($\operatorname{Pf}(A_6) = \operatorname{perm}_3$, $\det(A_6) = \operatorname{perm}_3^2$), and $8 \times 8$ integral affine alternating matrix $A'_8(X)$ expanded over all $105$ matchings of $K_8$ ($\operatorname{Pf}(A'_8) = F_{3,3}$) plus its $\mathbb{Z}[X]$ unimodular congruence;
   - $13 \times 13$ symmetric affine matrix $S_{13}(X)$ with $\det(S_{13}) = \operatorname{perm}_3$;
   - Four homogeneous multiplier matrices ($M_6, M_5, M'_6, M'_5$), normal Hessian $\det Q_6(l,r,s) = -4l^2r^2s^2$, and Glynn's $4$-term identity;
   - Signed lower-Hessenberg permanent identities $\det(\widetilde{H}_n) = H_n$ for $2 \le n \le 6$;
   - $6 \times 6$ zero-inverse Pfaffian congruence $P_2^\top A P_2$ and $\operatorname{Pf}(A) = \operatorname{Pf}(P_2^\top A P_2) = (a + c_1^\top w_2)\operatorname{Pf}(B)$ in all $15$ commuting indeterminates over $\mathbb{Z}$.
2. **Exact numeric matrix-congruence spot-checks**:
   - $8 \times 8$ over $\mathbb{Q}$ ($5$ rational instances, explicitly verifying $P_2^\top A P_2$, Pfaffian equality, and linear solver inverse);
   - $6 \times 6$ over $\mathbb{F}_2$ ($16$ binary instances covering both $a \in \{0,1\}$ independently across singular and nonsingular $B$).
