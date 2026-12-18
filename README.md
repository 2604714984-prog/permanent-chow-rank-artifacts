# Permanent Chow Rank Series — Lean 4 Formalizations and Exact Verification Scripts

Companion software and formal verification artifacts for the six-paper preprint series on the Chow rank, border rank, structural barriers, and determinant separation of the matrix permanent by **Rongyu Xu** (Johns Hopkins University, ORCID [`0009-0000-1463-0386`](https://orcid.org/0009-0000-1463-0386)).

Every Lean 4 repository in `lean4/` compiles with `0` `sorry`, `0` custom axioms (standard foundational axioms `{propext, Classical.choice, Quot.sound}` only), and clean kernel replay under Lean `v4.36.0` + `mathlib4 v4.36.0`. Every Python script in `scripts/` uses Python's standard library only, enforces a static AST zero-floating-point guard, and emits deterministic Unix LF output matching `CERTIFICATE_OUTPUT.txt` byte-for-byte on both Windows and Unix under `python -I -B -S`.

---

## 1. Series Map & Preprint Identifiers

| Series Paper | Title | Hexagon Preprint | Lean 4 Libraries (`lean4/`) | Exact Python Verifier (`scripts/`) |
|---|---|---|---|---|
| **Prior** | *The ordinary Chow rank of the permanent in orders three through ten* | [`hexagon:2611.01338`](https://hexagonmath.org/2611.01338) (`v2` submitted: `2611.01338v2`) | None (self-contained proofs) | `scripts/paper_prior_p3_p10/verify_prior_p3_p10.py` |
| **Paper 0** | *The Chow Rank of the Permanent: Barriers, Border Ranks, and Asymptotic Rigidity* (Expository Overview) | [`hexagon:2612.03766v1`](https://hexagonmath.org/2612.03766v1) (submitted; indexes all 7 companion IDs) | — (roadmap & verification ledger for the series) | — |
| **Paper 1** | *The Chow Rank of the Permanent and Rigidity of First-Derivative Covers in Large Orders* | [`hexagon:2612.02828`](https://hexagonmath.org/2612.02828v3) (`v4` submitted: `2612.02828v4`) | `lean4/paper1_large_n_flagship/` (`664` files; end-to-end for Theorems 1–3, `15,345/15,345` replay) | — |
| **Paper 2** | *Local multipliers and sums of products: Signed cancellation on every open set* | `hexagon:2612.03551v1` (submitted) | `lean4/paper2_local_multipliers/` (`43` files; core theorems, `257` handwritten theorems) | `scripts/paper2_local_multipliers/verify_paper2_tables.py` |
| **Paper 3** | *The Border Chow and Tensor Ranks of the 4×4 and 5×5 Permanents* | `hexagon:2612.03549v1` (submitted) | `lean4/paper3_border_p4/` (`29` files, `420/420` replay) & `lean4/paper3_border_p5/` (`54` files, `2,924/2,924` replay) — **100% unconditional end-to-end ($n=3,4,5$)** | `scripts/paper3_border_p4_p5/verify_border_p4_p5.py` |
| **Paper 4** | *Limits of Coupled Flattenings and Polynomial Certificates for the Permanent* | `hexagon:2612.03550v1` (submitted) | `lean4/paper4_global_barriers/` (`59` files, `616` theorems, `1,894/1,894` replay) | `scripts/paper4_global_barriers/verify_paper4_matrices.py` |
| **Paper 5** | *An Explicit, Asymptotically Sharp Lower Bound for the Chow Rank of the Permanent* | `hexagon:2612.03650v1` (submitted) | `lean4/paper5_alln_warmup/` (`209` files, Theorem 3 warm-up, `4,047/4,047` replay) & `lean4/paper5_alln_core/` (`38` files, partial analytic core `268` theorems, `926/926` replay; Theorems 1–2 themselves are proved analytically + exact rational script, not yet end-to-end in Lean 4) | `scripts/paper5_explicit_alln/verify_r107_certificate.py` |
| **Paper 6** | *The Chow Rank of the Determinant Exceeds 2^{n-1}* | `hexagon:2612.03543v1` (submitted) | None (computer-free paper proofs) | `scripts/paper6_determinant/verify_paper7_det.py` (optional cross-check) |

---

## 2. Reproducing the Standalone Zero-Float Python Certificates

All six scripts run completely offline using Python 3.9+ standard library only (`int`, `fractions.Fraction`, `math.comb`/`isqrt`/`lcm`/`prod`, `ast`, `hashlib`, `itertools`). From the repository root:

```bash
python -I -B -S scripts/paper_prior_p3_p10/verify_prior_p3_p10.py
python -I -B -S scripts/paper2_local_multipliers/verify_paper2_tables.py
python -I -B -S scripts/paper3_border_p4_p5/verify_border_p4_p5.py
python -I -B -S scripts/paper4_global_barriers/verify_paper4_matrices.py
python -I -B -S scripts/paper5_explicit_alln/verify_r107_certificate.py
python -I -B -S scripts/paper6_determinant/verify_paper7_det.py
```

Expected raw LF stdout checksums (matching each directory's `CERTIFICATE_OUTPUT.txt` byte-for-byte on both Windows and Unix):

| Script | Script SHA-256 | `CERTIFICATE_OUTPUT.txt` Size & SHA-256 |
|---|---|---|
| `verify_prior_p3_p10.py` | `ecc5b589c541731e869f224b42a59e032e5a150b514e7d2bc510d5e72da29358` | `999` B · `6abbef141e141569f3a50e22cc34cd01be5833cedb605fed1aeff6361889607b` |
| `verify_paper2_tables.py` | `bf923858301e5b5b60e4687c0dc7acfbee860955f3856d4e1e6466b7de1f7676` | `903` B · `efa1e79e6e949490ac69e3091afaad3d0851ce65cc8909682ff943d56cc00783` |
| `verify_border_p4_p5.py` | `eb0c8c94953a7c050b41f11d7abef8e818c810f4c014baddd54e760e7fa57f16` | `1,151` B · `8d6a06af850c6227256ece89d4d988ada3ef59079cdedf6c1b29906c2befe731` |
| `verify_paper4_matrices.py` | `ccd5f6dd1bfd401d33e66d736eb29b79f72020661c883413826bd8024387a2bf` | `381` B · `faf53746713444a8895adf7beb74a668f9d5e9fa389aade7d1bbd8eadadda44b` |
| `verify_r107_certificate.py` | `4a10e385f9d82f444b0435e828bc1e6713c03248f9a77d77add45c79b7cd1a8d` | `14,056` B · `41b753ed28d80ceb503e35e634948385bd2c15c838bda2596be9383a60dc4752` |
| `verify_paper7_det.py` | `19b67e33a9d6dd0231a7fcedbb18c84a3bd95a0f441010b203a153682a5a53f8` | `864` B · `1f4ba4bcdef9fd2ed9d0e7404a403a36ae4ca0b810a6a6abee81a8a7e2954a24` |

---

## 3. Reproducing the Lean 4 Formalizations (`v4.36.0` + `mathlib4 v4.36.0`)

Each directory under `lean4/` contains a standalone Lake project (`lean-toolchain`, `lakefile.toml`/`lakefile.lean`, `lake-manifest.json`, and all `.lean` modules, with `.lake/` build caches omitted). To build and replay any library:

```bash
cd lean4/<library_dir>/<project_root>
lake exe cache get
lake build
```

Where an `AxiomAudit.lean` file is provided (e.g., `PermExit1/AxiomAudit.lean`, `PermP4Grassmann/AxiomAudit.lean`, `PermR90P5Border/AxiomAudit.lean`, `PermPaper4Barriers/AxiomAudit.lean`, `PermR107Core/AxiomAudit.lean`), run `lake env lean <Module>/AxiomAudit.lean` to verify `0 sorry` and standard axioms `{propext, Classical.choice, Quot.sound}` via `Lean.Kernel.Environment.replay`.

---

## 4. License & Disclosure

- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**). See [`LICENSE`](LICENSE).
- **Provenance Statement**: This artifact repository was conceived, directed, and organized by the author, with OpenAI Codex and Google Gemini serving as research assistants for technical exploration, Lean 4 formalization, verification scripting, and copy-editing. All Lean 4 source libraries and standalone exact verification scripts are released for open inspection and independent verification.
