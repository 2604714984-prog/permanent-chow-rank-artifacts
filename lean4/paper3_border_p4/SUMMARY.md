# Paper 3 的 Lean 4 形式化

三阶和四阶的普通 Chow 秩、边界 Chow 秩、列分离精确秩和列分离边界秩分别都等于 **4** 和 **8**。主定理允许任意特征零域及给定的域嵌入。所有数学声明都在 `PermP4Grassmann` 命名空间下。

项目目录为 `D:\perm4_problem\research\manuscripts\hexagon_v1_20261216\formalization_upgrades\lean4_paper3_border_p4\`。对照原稿为 `..\..\paper3_border_p4_eq8\PAPER3_BORDER_CHOW_P4.tex`。本包直接定义 `target K n : MvPolynomial (Fin n × Fin n) K`，对应参考实现的 `(target K n).val`。不依赖其他 PERM 库。

## 主结果

```lean
p3_border_eq_4 {K : Type u} {L : Type v} [Field K] [Field L]
    [CharZero K] [CharZero L] (φ : K →+* L) :
    AtRank (Border L 3) 4 ∧ AtRank (Ordinary K 3) 4 ∧
    AtRank (ColumnBorder L 3) 4 ∧ AtRank (ColumnOrdinary K 3) 4

p4_border_eq_8 {K : Type u} {L : Type v} [Field K] [Field L]
    [CharZero K] [CharZero L] (φ : K →+* L) :
    AtRank (Border L 4) 8 ∧ AtRank (Ordinary K 4) 8 ∧
    AtRank (ColumnBorder L 4) 8 ∧ AtRank (ColumnOrdinary K 4) 8

waring_chow_ineq {K : Type u} [Field K] {n m : ℕ} [CharZero K]
    (hn : 2 ≤ n) (h : Border K n m) :
    WaringBorder K n (m * 2^(n-1))
```

`AtRank P r` 定义为 `P r ∧ ∀ k, P k → r ≤ k`。`zcl` 采用参考库的全部线性坐标多项式测试。允许零因子、重复因子、相关因子和任意混合，`ordinary_iff_products` 给出显式权重与无权求和的等价。Waring 使用带权幂和。`SIGNATURES.txt` 保存 Lean 实际打印的完整类型及主定理公理依赖，已另行编译检验不同宇宙的域嵌入及 `L = AlgebraicClosure K` 的四阶实例。

## 证明与文件

下列文件相对于项目目录。引理 2 用仿射锥上的 Zariski 闭性表达。特征零域上的主证明只需在剩余域得到平面，两个四阶平面取自同一次特化。一般闭性定理在代数闭底域上另证下降。整个证明仅将总和及投影矩阵整化。

| 文件 | 主要声明与用途 |
|---|---|
| `PermP4Grassmann.lean` | 导入完整数学库 |
| `PermP4Grassmann/Basic.lean` | `target`、`exactLocus`、`Test`、`zcl`、四个秩谓词及标量扩张 |
| `PermP4Grassmann/SubpermPlane.lean` | `rho_surjective`、`rho_detects`、`subperm_plane_three`、`subperm_plane_four` |
| `PermP4Grassmann/SymmetricSquare.lean` | `Quadratic.hessian_injOn`、`Quadratic.polynomial_plane_three`、`Quadratic.polynomial_plane_four`，原多项式子空间的交为零或维数至多 1 |
| `PermP4Grassmann/Polarization.lean` | `cat3`、`cat4`、`proj`、`exact3_rank`、`exact4_rank`，消去一项或两项后秩至多 6 或 30 |
| `PermP4Grassmann/Target.lean` | `FullDerivative.target_entry`、`target3_entry`、`target4_entry`，由原始永久式逐坐标求导 |
| `PermP4Grassmann/ProjectedRank.lean` | `proj_zero_iff`、`Blocks.target4_factor`、`projected3_rank`、`projected4_rank`，目标秩为 9 或至少 34 |
| `PermP4Grassmann/Valuation.lean` | `Parametric.kernel_le`、`Parametric.center`、`lift_closure`，通用表及赋值环提升 |
| `PermP4Grassmann/Echelon.lean` | `integral_echelon`、`integral_projection`、`rank_residue_le`，同主元约化及秩不增 |
| `PermP4Grassmann/GrassmannClosed.lean` | `grassmann_three_plane`、`grassmann_four_planes`，对真实闭包中任意点传递投影秩上界 |
| `PermP4Grassmann/Incidence.lean` | `slot`、`cut`、`incidence`，一般矩阵的双侧投影 |
| `PermP4Grassmann/ChartTransfer.lean` | `cut_rank_eq`、`quotient_chart`、`specialize_incidence` |
| `PermP4Grassmann/Family.lean` | `family_lift`，同时提升矩阵族与见证 |
| `PermP4Grassmann/FamilyRank.lean` | `family_rank_le`、`family_rank_eq`，传递逐点矩阵分解和秩 |
| `PermP4Grassmann/Descent.lean` | `incidence_descent`，用有限生成代数的有理点保留三项秩 |
| `PermP4Grassmann/IncidenceClosed.lean` | `incidence_geometric`、`incidence_closed` |
| `PermP4Grassmann/Loci.lean` | `pi₂_kernel`、`target_three_plane`、`target_four_planes`、`Loci.single_closed`、`Loci.bilateral_closed`，任意维数和阈值 |
| `PermP4Grassmann/Glynn.lean` | `column_upper`、`Glynn.polarization`、`waring_chow_ineq` |
| `PermP4Grassmann/Tensor.lean` | `theta_injective`、`TensorSpace.theta_closed`、`columnOrdinary_iff_tensorOrdinary`、`columnBorder_iff_tensorBorder` |
| `PermP4Grassmann/Main.lean` | `not_border_three`、`not_border_four`、两个主定理、`tensor_ranks`、`rank_hierarchy` |
| `PermP4Grassmann/AxiomAudit.lean` | 独立重放命令，按参考文件仅替换模块根名与预期模块数 |

## 验收

`lean-toolchain` 固定 Lean 4.36.0，`lakefile.toml` 和 `lake-manifest.json` 使用本目录预置的 mathlib 4.36.0 及本地路径依赖。21 个 Lean 文件含 20 个数学模块和 1 个只执行检查的文件。源文件有 190 个显式定理，六个禁用词均未出现。

| 检查 | 结果 | 完整输出 |
|---|---|---|
| `lake build` | 退出 0，4436 个构建任务，无警告 | `BUILD.txt` |
| `lake env lean PermP4Grassmann/AxiomAudit.lean` | 退出 0，`modules=20 replay=420 verified=420` | `REPLAY_AUDIT.txt` |
| `lake env leanchecker --verbose PermP4Grassmann.<模块名>` | 含声明的 19 个模块分别运行，19/19 退出 0 | `LEANCHECKER.txt` |

内核重放包括生成的私有声明。420 条中有 304 条定理、116 条其他声明，公理依赖均为 `{propext, Classical.choice, Quot.sound}` 的子集。入口文件只导入 `Main`，全库审计也把它计入 20 个模块。

`leanchecker` 一次加载全项目时，分别设置 `LEAN_NUM_THREADS=3` 和 `1` 都返回 `-1073741819`，没有诊断输出，原因未确定。上表记录了逐模块复核结果。全库 `AxiomAudit` 在一个进程中成功执行了 `base.toKernelEnv.replay todo`。

## 复现

在项目目录使用 Lean 4.36.0 自带的 Lake，保留预置目录 `.lake/packages`。以下 PowerShell 命令会在检测到失败时停止。

```powershell
$env:PATH = 'C:\Users\rongyu\.elan\toolchains\leanprover--lean4---v4.36.0\bin;' + $env:PATH
$env:OMP_NUM_THREADS = '1'
$env:LEAN_NUM_THREADS = '3'
$env:TEMP = $env:TMP = (Resolve-Path -LiteralPath .lake).Path
lake build
if ($LASTEXITCODE -ne 0) { throw 'Build failed' }
lake env lean PermP4Grassmann/AxiomAudit.lean
if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
$env:LEAN_NUM_THREADS = '1'
foreach ($file in Get-ChildItem PermP4Grassmann/*.lean -Exclude AxiomAudit.lean) {
    lake env leanchecker --verbose "PermP4Grassmann.$($file.BaseName)"
    if ($LASTEXITCODE -ne 0) { throw $file.Name }
}
```
