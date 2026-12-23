# Permanent Chow Rank Series — Lean 4 Formalizations and Exact Verification Scripts

Companion software and formal verification artifacts for the Permanent Chow Rank preprint series and December 2026 companion works by **Rongyu Xu** (Johns Hopkins University, ORCID [`0009-0000-1463-0386`](https://orcid.org/0009-0000-1463-0386)).

Every Lean 4 repository in `lean4/` compiles with `0` `sorry`, `0` custom axioms (standard foundational axioms `{propext, Classical.choice, Quot.sound}` only), and clean kernel replay under Lean `v4.36.0` + `mathlib4 v4.36.0`. Every Python script in `scripts/` uses Python's standard library only, enforces zero floating-point arithmetic, and emits deterministic Unix LF output matching `CERTIFICATE_OUTPUT.txt` (or `order_four.json`) byte-for-byte on both Windows and Unix under `python -I -B -S` (the `v1.1.0` companion & Paper 6 `v3` scripts also run identically under `python -O -I -B -S`, while the Paper 5 scripts enforce `if not __debug__: raise RuntimeError("Run without -O")` to prevent stripping `assert` guards).

---

## 1. Core Series Map & Preprint Identifiers

| Series Paper | Title | Hexagon Preprint | Lean 4 Libraries (`lean4/`) | Exact Python Verifier (`scripts/`) |
|---|---|---|---|---|
| **Prior** | *The ordinary Chow rank of the permanent in orders three through ten* | [`hexagon:2611.01338v2`](https://hexagonmath.org/2611.01338) (`127` pp) | None (self-contained proofs) | `scripts/paper_prior_p3_p10/verify_prior_p3_p10.py` |
| **Paper 0** | *The Chow Rank of the Permanent: Barriers, Border Ranks, and Asymptotic Rigidity* (Expository Overview) | [`hexagon:2612.03766`](https://hexagonmath.org/2612.03766) (`v3`, `15` pp; revised 23 Dec 2026, indexes all 10 companion works) | — (roadmap & verification ledger for the series) | — |
| **Paper 1** | *The Chow Rank of the Permanent and Rigidity of First-Derivative Covers in Large Orders* | [`hexagon:2612.02828`](https://hexagonmath.org/2612.02828) (`v7`, `84–85` pp; revised 23 Dec 2026) | [`lean4/paper1_large_n_flagship/`](lean4/paper1_large_n_flagship/README.md) (`660` frozen modules + `100` supplement modules = `760` modules; **end-to-end Theorems 1–3 in both cover-first and scalar-first orders + $n=4$ 2nd-deriv minimum 7**, `17,094` replayed declarations) | `scripts/paper1_order_four/order_four.py` |
| **Paper 2** | *Local multipliers and sums of products: Signed cancellation on every open set* | [`hexagon:2612.03551`](https://hexagonmath.org/2612.03551) (`v2`, `29` pp; revised 23 Dec 2026) | `lean4/paper2_local_multipliers/` (`40` `.lean` files / `43` total; core algebraic/geometric theorems, `257` handwritten theorems; cost-`(m+1)` sharpness via rank-one matrix family) | `scripts/paper2_local_multipliers/verify_paper2_tables.py` |
| **Paper 3** | *The Border Chow and Tensor Ranks of the 4×4 and 5×5 Permanents* | [`hexagon:2612.03549`](https://hexagonmath.org/2612.03549) (`v2`, `20` pp; revised 23 Dec 2026) | `lean4/paper3_border_p4/` (`21` `.lean` files, `420/420` replay) & `lean4/paper3_border_p5/` (`49` `.lean` files, `2,924/2,924` replay) — **`70` `.lean` files across two archives; unconditional for $n=3,4$ and $n=5$ polynomial-model ranks (raw-tensor $R_K(T_5)=16$ by two-archive composition)** | `scripts/paper3_border_p4_p5/verify_border_p4_p5.py` |
| **Paper 4** | *Limits of Coupled Flattenings and Polynomial Certificates for the Permanent* | [`hexagon:2612.03550`](https://hexagonmath.org/2612.03550) (`v2`, `23` pp; revised 23 Dec 2026) | `lean4/paper4_global_barriers/` (`52` `.lean` files / `59` total, `616` theorems, `1,894/1,894` replay; verifies Glynn's upper bound, bandwidth bounds of Thm 3 for $a+3 \le n$, Lemma 1, Thms 5–6, main flat-limit clauses, and conditional cores of Thms 2(2) and 4) | `scripts/paper4_global_barriers/verify_paper4_matrices.py` |
| **Paper 5** | *An Explicit, Asymptotically Sharp Lower Bound for the Chow Rank of the Permanent* | [`hexagon:2612.03650`](https://hexagonmath.org/2612.03650) (`v2`, `41` pp; revised 23 Dec 2026) | `lean4/paper5_alln_warmup/` (`206` `.lean` files, Theorem 3 warm-up inequalities, `4,047/4,047` replay) & `lean4/paper5_alln_core/` (`31` `.lean` files, partial analytic core `268` theorems, `926/926` replay; `237` `.lean` files total) | `scripts/paper5_explicit_alln_v2/verify_explicit_alln_certificate.py` (**v2**; legacy v1 archived in `scripts/paper5_explicit_alln/`) |
| **Paper 6** | *The Chow Rank of the Determinant Exceeds $2^{n-1}$* | [`hexagon:2612.03543`](https://hexagonmath.org/2612.03543) (`v3` journal edition, `26` pp) | None (computer-free paper proofs) | `scripts/paper6_determinant_v3/verify_det_chow_rank.py` (**v3**; legacy v1/v2 archived in `scripts/paper6_determinant/`) |

---

## 1B. Extended December 2026 Companion Papers (`v1.1.0` / `v1.2.0`)

| Companion | Title | Hexagon Preprint | Proof Scope | Exact Python Verifier (`scripts/`) |
|---|---|---|---|---|
| **T1-1** | *Exact Determinantal Complexity of Universal Sums of Products of Linear Forms* | [`hexagon:2612.04673`](https://hexagonmath.org/2612.04673) (`v2`, `21` pp; revised 23 Dec 2026) | Computer-free all-field proofs + optional symbolic cross-check | `scripts/t1_1_ju_det_complexity/verify_ju_det_complexity.py` |
| **T1-2** | *Super-Exponential Border Chow Rank of Inversion-Weighted $q$-Permanents over Arbitrary Fields* | [`hexagon:2612.04674`](https://hexagonmath.org/2612.04674) (`v2`, `15` pp; revised 23 Dec 2026) | Computer-free main theorems & tails + exact $\mathbb{Z}[q]$ certificate for $n=6$ and $3 \le n \le 559$ | `scripts/t1_2_quantum_qperm/verify_quantum_qperm.py` |
| **T1-3** | *A Sharp Joint Carlen--Lieb--Loss Inequality for the Permanent and Determinant of Complex Matrices* | [`hexagon:2612.04676`](https://hexagonmath.org/2612.04676) (`v2`, `18` pp; revised 23 Dec 2026) | Self-contained analytic/algebraic proofs + exact verifier for Table 1 ($4 \le n \le 10$) and $n=3,4$ SOS Gram certificates | `scripts/t1_3_joint_cll/verify_joint_cll.py` |

---

## 2. Reproducing the Standalone Zero-Float Python Certificates

All twelve scripts (including two preserved legacy archives) run completely offline using Python 3.10+ standard library only (`int`, `fractions.Fraction`, `math.comb`/`isqrt`/`lcm`/`prod`, `ast`, `hashlib`, `itertools`, `json`). From the repository root:

```bash
# Core series scripts (v1.0.1 / v1.2.0)
python -I -B -S scripts/paper_prior_p3_p10/verify_prior_p3_p10.py
python -I -B -S scripts/paper1_order_four/order_four.py
python -I -B -S scripts/paper2_local_multipliers/verify_paper2_tables.py
python -I -B -S scripts/paper3_border_p4_p5/verify_border_p4_p5.py
python -I -B -S scripts/paper4_global_barriers/verify_paper4_matrices.py
python -I -B -S scripts/paper5_explicit_alln_v2/verify_explicit_alln_certificate.py  # v2 (must run without -O)

# Preserved legacy v1/v2 scripts
python -I -B -S scripts/paper5_explicit_alln/verify_r107_certificate.py            # legacy v1 (must run without -O)
python -I -B -S scripts/paper6_determinant/verify_paper7_det.py                    # legacy v1/v2

# Journal-edition & companion scripts (v1.1.0+; also byte-identical under -O -I -B -S)
python -I -B -S scripts/paper6_determinant_v3/verify_det_chow_rank.py
python -I -B -S scripts/t1_1_ju_det_complexity/verify_ju_det_complexity.py
python -I -B -S scripts/t1_2_quantum_qperm/verify_quantum_qperm.py
python -I -B -S scripts/t1_3_joint_cll/verify_joint_cll.py
```

Expected raw LF stdout checksums (matching each directory's `CERTIFICATE_OUTPUT.txt`, or `order_four.json` for `order_four.py`, byte-for-byte on both Windows and Unix):

| Script | Script SHA-256 | `CERTIFICATE_OUTPUT.txt` Size & SHA-256 |
|---|---|---|
| `scripts/paper_prior_p3_p10/verify_prior_p3_p10.py` | `ecc5b589c541731e869f224b42a59e032e5a150b514e7d2bc510d5e72da29358` | `999` B · `6abbef141e141569f3a50e22cc34cd01be5833cedb605fed1aeff6361889607b` |
| `scripts/paper1_order_four/order_four.py` | `0d416093f7e960e442759387980710d5ce71542b08fb06fef61766c7be29068f` | `1,240` B (`order_four.json`) · `bf9b9a4786944d707a6db043252e513d0bbf5df5c4fcb8d321d707208f88b724` |
| `scripts/paper2_local_multipliers/verify_paper2_tables.py` | `bf923858301e5b5b60e4687c0dc7acfbee860955f3856d4e1e6466b7de1f7676` | `903` B · `efa1e79e6e949490ac69e3091afaad3d0851ce65cc8909682ff943d56cc00783` |
| `scripts/paper3_border_p4_p5/verify_border_p4_p5.py` | `eb0c8c94953a7c050b41f11d7abef8e818c810f4c014baddd54e760e7fa57f16` | `1,151` B · `8d6a06af850c6227256ece89d4d988ada3ef59079cdedf6c1b29906c2befe731` |
| `scripts/paper4_global_barriers/verify_paper4_matrices.py` | `ccd5f6dd1bfd401d33e66d736eb29b79f72020661c883413826bd8024387a2bf` | `381` B · `faf53746713444a8895adf7beb74a668f9d5e9fa389aade7d1bbd8eadadda44b` |
| `scripts/paper5_explicit_alln/verify_r107_certificate.py` (legacy v1) | `4a10e385f9d82f444b0435e828bc1e6713c03248f9a77d77add45c79b7cd1a8d` | `14,056` B · `41b753ed28d80ceb503e35e634948385bd2c15c838bda2596be9383a60dc4752` |
| `scripts/paper5_explicit_alln_v2/verify_explicit_alln_certificate.py` (**v2**) | `8bf5d125dd7fce2304171ac3b9073eec6243281dec47ccdd80d818010e686271` | `14,135` B · `e7a24202993117664f66e098242369b2608aad81a148694f1ff9dffef472ce7e` |
| `scripts/paper6_determinant/verify_paper7_det.py` (legacy v1/v2) | `19b67e33a9d6dd0231a7fcedbb18c84a3bd95a0f441010b203a153682a5a53f8` | `864` B · `1f4ba4bcdef9fd2ed9d0e7404a403a36ae4ca0b810a6a6abee81a8a7e2954a24` |
| `scripts/paper6_determinant_v3/verify_det_chow_rank.py` (**v3**) | `a4cf9d2416079d39c19d1319b3f80604a4f044a8ffc9a7138216994404ae8553` | `871` B · `0366e3379f8a3904b17b0a6ce3dab90ce225dc2e67ca02ba6b20f957618fa501` |
| `scripts/t1_1_ju_det_complexity/verify_ju_det_complexity.py` | `1f1862318ccdd145b6bddaebb0e7e443a78f10f27009e948df898bcea01a8072` | `1,485` B · `d5cc1c30c8878c41ba478c31637e11143ac7f12aad3c2216a12c87108681cc47` |
| `scripts/t1_2_quantum_qperm/verify_quantum_qperm.py` | `073fa9cab9aad59ccf14dee6e104681772bd7f509a4fc1ee3373873f07f3a093` | `558` B · `eaf795d11a1aa89f237c931c96d9d06bc36957efd291742b340fda10da8295d8` |
| `scripts/t1_3_joint_cll/verify_joint_cll.py` | `d7808258e7ee6da8d9dc4de0084080946fbbb6c82b811f80635b9b3fd98de057` | `523` B · `b20a3506cd2f8d9ceb398a47e752a2ed3b1f009a62919664e004a776d2496f9e` |

---

## 3. Reproducing the Lean 4 Formalizations (`v4.36.0` + `mathlib4 v4.36.0`)

Each directory under `lean4/` contains a standalone Lake project (`lean-toolchain`, `lakefile.toml`/`lakefile.lean`, `lake-manifest.json`, and all `.lean` modules, with `.lake/` build caches omitted). To build and replay any library:

```bash
cd lean4/<library_dir>/<project_root>
lake exe cache get
lake build
```

For Paper 1 (large-$n$ flagship), see [`lean4/paper1_large_n_flagship/README.md`](lean4/paper1_large_n_flagship/README.md) for a quick theorem index, [`lean4/paper1_large_n_flagship/Paper1Theorems.lean`](lean4/paper1_large_n_flagship/Paper1Theorems.lean) for read-only named entry points (`Theorem1_ExactChowRank`, `Theorem2_MinimalUniqueness`, `Theorem3_FirstDerivativeCover`; run `lake env lean ../Paper1Theorems.lean` from `lean4_exit1/`), [`lean4/paper1_large_n_flagship/STATEMENT_AUDIT.md`](lean4/paper1_large_n_flagship/STATEMENT_AUDIT.md) for a line-by-line referee audit of the trusted polynomial definitions, and [`lean4/paper1_large_n_flagship/Lemma30Check.lean`](lean4/paper1_large_n_flagship/Lemma30Check.lean) for the optional Lemma 30 small-sample window check (`lake env lean ../Lemma30Check.lean`), and [`lean4/paper1_large_n_flagship/paper1_supplement/`](lean4/paper1_large_n_flagship/paper1_supplement/README.md) for the 100-module supplement (`760`-module joint replay `REPLAY|760|17134|40`, independent scalar-first proof order, exact $n=4$ second-derivative cover minimum 7, and 97-item proof map).

Where an `AxiomAudit.lean` file is provided (e.g., `PermExit1/AxiomAudit.lean`, `PermP4Grassmann/AxiomAudit.lean`, `PermR90P5Border/AxiomAudit.lean`, `PermPaper4Barriers/AxiomAudit.lean`, `PermR107Core/AxiomAudit.lean`), run `lake env lean <Module>/AxiomAudit.lean` to verify `0 sorry` and standard axioms `{propext, Classical.choice, Quot.sound}` via `Lean.Kernel.Environment.replay`.

---

## 4. License & Disclosure

- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**). See [`LICENSE`](LICENSE).
- **Provenance Statement**: The author conceived and formulated this research program, established the mathematical objectives and verification protocol, directed the formalization and archival structure throughout, reviewed the theorem statements, raw formal definitions, and standalone verification outputs, and holds sole authorship and full scientific responsibility for the repository and its disclosures. Commercial generative AI tools (OpenAI Codex and Google Gemini) were used under the author's direction as subordinate assistants for exploratory computations, Lean 4 formalization support, verification scripting, and exposition editing; all proofs and scripts are self-contained and require no AI invocation to verify.
