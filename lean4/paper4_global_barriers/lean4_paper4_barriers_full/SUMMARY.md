# Paper 4 · Lean 4 形式化与核验范围

截至 2026-12-16，本目录的独立库为 `PermPaper4Barriers`。数学规格来自 [Paper 4 原稿](../../paper4_global_barriers/PAPER4_FLATTENING_AND_CERTIFICATE_LIMITS.tex)。所有证明都使用随本目录配置的 Lean 和 mathlib v4.36.0。本文只报告本库中的结论，未改动原稿、冻结库或其他项目记录。

**结论**　自由端点的一般带宽秩上界、全部三次忠实性、任意截断阶的梯度定理、命名槽次数界、三阶尖锐性和一般 DVR 的 Smith 跳跃公式均已核验。Curve A 给出了从四阶开始的真实平坦商反例，Curve B 给出了两条中央层的饱和秩和负缺陷。定理 4 及定理 2(2) 的表示论构造仍有缺口，不能据此声称整篇论文已形式化。

## 验证记录

| 检查 | 实测结果 | 证据 |
|---|---|---|
| `lake build` | 退出 0，6,264 个 Lake 作业，0 条警告，包含已缓存的依赖和增量构建 | [BUILD.txt](BUILD.txt) |
| `lake env lean PermPaper4Barriers/AxiomAudit.lean` | 退出 0，51 个库模块，`replay=1894 verified=1894` | [REPLAY_AUDIT.txt](REPLAY_AUDIT.txt) |
| 各模块独立运行 `lake env leanchecker --verbose PermPaper4Barriers.<Mod>` | 51 次退出 0，逐次确认输出包含该模块的重放行，单线程 | [LEANCHECKER.txt](LEANCHECKER.txt) |
| 源码扫描与签名核对 | 52 个本库 Lean 文件的六类禁用标记均为 0。616 条显式源码定理逐条匹配内核环境和审计清单 | 本文后半部按模块给出签名 |

[库入口](PermPaper4Barriers.lean) 公开导入 50 个数学模块。入口只有导入语句，内核声明数为 0。内核重放的 51 个模块是 50 个数学模块加入口。逐模块检查的 51 个模块是 50 个数学模块加单独的 [AxiomAudit](PermPaper4Barriers/AxiomAudit.lean) 命令文件。两种检查的计数相同，范围有上述差别。审计命令不属于库的导入闭包。

审计载入所有模块的私有部分，以库外依赖重建基环境，拒绝重复名、基环境重叠、自定义公理、非安全及部分定义。它调用 `Lean.Kernel.Environment.replay` 重放所有声明，再逐个核对重放结果和传递依赖。1,894 个唯一常量中，Lean 标记为定理的有 1,477 个（含自动生成的等式、辅助证明等），其余 417 个为其他声明。616 是显式声明的定理数量。每个常量的传递公理集均包含于 `{propext, Classical.choice, Quot.sound}`。外部 mathlib 作为基环境导入，审计对象是本库。

使用本机原生 Lean 工具链，离线依赖位于 `.lake/packages`。预置清单仍写有 Paper 3 的名称，已仅将本目录 `lake-manifest.json` 的顶层包名校正为 `PermPaper4Barriers`。依赖路径未变。标准复核命令如下，在本目录使用 PowerShell 运行。

```powershell
$env:Path = 'C:\Users\rongyu\.elan\toolchains\leanprover--lean4---v4.36.0\bin;' + $env:Path
$env:OMP_NUM_THREADS='1'
$env:LEAN_NUM_THREADS='3'
$env:TEMP=$env:TMP=(Resolve-Path -LiteralPath .lake).Path
lake build
lake env lean PermPaper4Barriers/AxiomAudit.lean -o .lake/build/lib/lean/PermPaper4Barriers/AxiomAudit.olean
lake env lean PermPaper4Barriers/AxiomAudit.lean
$env:LEAN_NUM_THREADS='1'
Get-ChildItem -LiteralPath PermPaper4Barriers -Filter '*.lean' | ForEach-Object {
  lake env leanchecker --verbose "PermPaper4Barriers.$($_.BaseName)"
  if ($LASTEXITCODE -ne 0) { throw $_.Name }
}
```

## 论文对应关系与假设

下文省略公共前缀 `PermPaper4Barriers.`。**无条件**指只使用原陈述的数学条件及坐标选择，不额外假定待证的秩估计、忠实性或分解存在性。辅助定理适用的具体前提均见后附的类型。令 `G = 2^(n−1)`，`C = n.choose (n/2)`。

### 定理 3　自由端点

**一般秩界已完成。** [BandTheorem](PermPaper4Barriers/BandTheorem.lean) 的 `Band.Symbol` 以辅助空间基向量编号，给出源、靶对称幂坐标同构、符号多项式的齐次次数和非零带宽条件，以及纯幂上的项值。源的矩阵列是对偶基坐标。无需群等变性、额外行费用、预选非零主子式或一般乘积上的作用公式。

- `Band.polarized_action` 从纯幂作用求出乘积上的矩阵分解。端点满秩、公共非空开集、Glynn 求和、低次特征正交、压缩和带状匹配共同给出 `Band.polarized_band`。`Band.attained` 与 `Band.splitRank_pos` 证明原域乘积最大秩取到且非零算子的分母为正。
- `Band.free_endpoint` 和 `Band.rank_quotient` 在 `2 ≤ n, a ≤ n` 下给出 `rank N(Pₙ) ≤ U(n,a) · splitRank N` 和 `Q(N) ≤ U(n,a)`。其中 `U` 是 `k=0,…,n−a` 上的最大值。每个窗口恰为 `0 ≤ i < n` 且 `k ≤ i+1, i ≤ k+a` 的所有 `(n−1).choose i` 之和，自动处理越界项。
- `Band.strict`、`Band.free_endpoint_strict` 和 `Band.rank_below` 覆盖全部 `a+3 ≤ n`，得到 `U ≤ G−1` 与 `Q < G`。这样写避免自然数截断减法把 `n=2, a=0` 错纳入严格界。
- `Band.eleven` 给出 672、792、912。`Band.centered` 和 `Band.single_sqrt` 给出 `n ≥ 12` 指定单窗口的确切两尾损失和至少 2 的缺口，使用 `Nat.sqrt (n−1)+1` 表示向上取整。`Band.peak` 与 `Band.decay` 给出中央二项式上界和 `a=o(√n)` 的衰减。
- **未覆盖**　`a/√n → c > 0` 时的高斯积分极限。

### 定理 4　共同扭转的 Young 展平

**数值部分已完成，普遍算子结论仍有条件。** [Young](PermPaper4Barriers/Young.lean) 用 mathlib 的 Young 图、实际行长、钩长、内容和正负行间的混合因子定义 `Young.D`。它是论文 Weyl 维数的显式乘积。尚未证明一般有理不可约表示的维数等于这个乘积。

- `Young.mixed_bounds`、`Young.D_growth`、`Young.weyl_ratio` 对任意图对及满足 `|β|+|δ| ≤ h ≤ u`、`h < 2t`、`t=u+1−h` 的参数，证明 `D(u+n)/D(u) ≤ (1+n/t)^h / (1−h²/(4t²))`。
- `Young.length_gate`、`Young.quadratic_mixed`、`Young.quadratic_ceiling` 和 `Young.quadratic_ratio` 对 `n ≥ 128, h ≤ n²/1024` 给出长度门槛和维数比上界 `2^(1+n/512)`。`Young.log_decay` 证明对任意固定正 ε，盒数最终至多 `(1/2−ε)n log n` 时，中央二项式乘以 Weyl 上界再除以 G 趋于零。
- `Young.grouped_ranks` 从显式因子分解、单射及维数条件推出两个秩估计。`Young.grouped_max`、`Young.grouped_weyl_ratio` 由组估计推出秩商界。`Young.signed_loss`、`Young.orientation`、`Young.shear_loss`、`Young.surviving_dimension`、`Young.quadratic_rank_reduction` 证明定向、特征包核、特殊化损失及剩余维数的推导。
- [YoungPhysical](PermPaper4Barriers/YoungPhysical.lean) 的 `Young.permanent_reduction` 使用真实 `Band.quotient N`，在显式输入下得到 `Q(N) ≤ G−2^(n/10)`，再由 `Young.strict_deficit` 得到严格界。输入包括剪切协变性、分组尺寸、`hV, hC, hS, hE` 给出的维数与秩控制、`hi` 单射和 `horb` 轨道低次展开。
- **未覆盖**　由任意共同扭转的 GL 等变算子构造 Cartan/Pieri 模块、兼容归一化的重数矩阵及上述映射，证明 Schur–Weyl 限制和迹估计在这些真实空间上适用，并推出所有额外输入。因此不能对全部该类算子无条件断言上述秩缺口。

### 定理 2(2)　深图剪枝

**剪枝推导已完成，Cauchy 分解的存在性仍有条件。** `Deep.Shape` 使用带尾零的分拆，`N=q+2`。`Deep.all_twists` 由源相邻间隔大于 `H+2n+2` 和逐项上增量至多 n，直接推出对每个整数 z，正源长度加负靶长度大于 `N−n` 且盒数大于 H。`Deep.deleted_card`、`Deep.weyl_le`、`Deep.deleted_mass`、`Deep.deleted_fraction`、`Deep.estimate_limit` 证明删除量与渐近估计。

- `Deep.amplify_lower`、`Deep.amplify_upper`、`Deep.orbit_hom`、`Deep.amplify_equivariant` 从实际矩阵和多项式作用构造放大算子。`Deep.restrict_rank` 控制删源造成的损失。`Deep.increment` 从两个次数各自的权数据推出非零块的单坐标增量上界。
- [DeepPieri](PermPaper4Barriers/DeepPieri.lean) 的 `Deep.cauchy_pruning` 对非零 M、任意目标 P 及 `0 ≤ θ < rank(M(P))/productRank(M)`，证明在充分大的 D 上，给定两个分解等价、源块维数上界及各自的 `CauchyWeights`，删源算子仍多项式等变，乘积分母为正、秩商大于 θ，且保留的非零块在所有共同整数扭转下均越过两个门槛。这里不预设剪枝后的秩或非零块增量。
- **未覆盖**　次数 D、D+n 的坐标环 Cauchy 分解在任意特征零域的存在，分拆标签与不可约表示的识别，源块 Weyl 维数上界，以及 `CauchyWeights` 中的块对角性、权上界、顶权生成及对偶分离。尚未据此无条件证明两个上确界相等。

### 引理 4.1　分裂锥三次忠实性

**完成。** [CubicFaithfulness](PermPaper4Barriers/CubicFaithfulness.lean) 的 `Cubic.split_faithful` 允许任意有限变量集、任意特征零域和次数 n 齐次形式上的任意满射线性坐标。这覆盖坐标同构。对所有 `n ≥ 3` 和 `0 ≤ d ≤ 3`，若 d 次齐次方程在全部分裂形式上为零，则多项式为零。`Cubic.cubic_faithful` 将同一结论用于实际梯度像。因子可相关、重复或为零。没有外置的三次忠实性前提。

本库使用了独立的代数证明。把三次式表示成对称三线性形式的对角限制，先对三个公共槽作有限差分，再在任意三个向量 x、y、z 上取平衡次数。`Cubic.base` 组合十条关系消去其余项，得到 `72·T(x³,y³,z³)=0`。`Cubic.raise_degree` 组合七条关系得到 `6·T(x³A,y³B,z³C)=0`。特征零允许消去这两个常数。`Cubic.cubes`、`Cubic.extend_cubes`、`Cubic.all_products` 以极化和子模乘法归纳推广到整个齐次分量。对较低次数乘一个坐标的适当幂，空坐标集另行处理。此证明不依赖 [原稿的整数矩阵脚本](../../paper4_global_barriers/verify_paper4_matrices.py)。两张大矩阵本身的秩值未作为独立 Lean 命题重演。

### 定理 5、Remark 3 和 Example 1

**完成下述数学结论。**

- `Grad.gradient_on_open`、`Grad.open_actual_blocks` 处理任意有限父项集、任意截断阶 b 和任意非空 Zariski 开集。一般 b 的前提恰是该锥在次数至多 b 的齐次忠实性。结论对盒内每个 a 给出配对值 `−(∑aᵢ)!/∏aᵢ!` 和实际非零块，包括顶块、至少 `(b+1)^m` 个不同多次数块、总次数至少 bm。这里统计多齐次块。每个非零块至少含一个单项式。
- `Grad.nonlinear_exclusion`、`Grad.open_nonlinear` 和 `Grad.open_pure_residual` 给出非线性排除区和零常数项纯残差结论。正因子个数编码为 `d t + 1`。`Grad.secant_total` 证明次数至多 bm 的任意多项式在所有 m 项和上消失即为零。`Grad.gradient_secant`、`Grad.secant_faithful` 用所有在 m 项和上消失的多项式定义割线锥闭包，并给出齐次忠实性。
- `Cubic.cubic_gradient`、`Cubic.cubic_nonlinear`、`Cubic.cubic_secant` 在 `n ≥ 3` 时无条件获得三次截断。`Grad.quadratic_faithful` 完成二阶情形。`Grad.permanent_gradient`、`Grad.alln_nonlinear`、`Grad.alln_pure_residual`、`Grad.alln_secant` 用实际永久式及全梯度给出统一版本，其中 `bound 2 = 2`，`n ≥ 3` 时 `bound n = 3`。因而后者强制至少 `4^m` 块及 `3m` 次。`Grad.chart` 构造有限坐标，`Grad.faithful` 用 Euler 恒等式证明梯度单射。
- **Remark 3**　`Slot.named_slots` 和 [Slot.permanent](PermPaper4Barriers/SlotIdentity.lean) 允许乘子直接读取命名槽。二次忠实性给出有限求值加权公式，槽位置换平均把每槽一次的部分送到乘积上的线性泛函，独立缩放提取每个平衡块。`Slot.permanent` 得到每个槽都为二次的顶块、至少 `3^m` 个平衡块和总槽次数至少 `2nm`。未另行证明原稿中关于平衡子代数补空间的表示论说明及所列维数算例。
- **Example 1**　`Grad.Sharp.permanent_slice` 将三阶永久式限制为 `x²y+z³`。用三次极化实现 Hessian，`Grad.Sharp.hdet_product` 同时覆盖奇异因子矩阵。`Grad.Sharp.obstruction_split`、`Grad.Sharp.obstruction_target` 验证四次式在分裂点为 0、在目标为 −24。[Grad.Sharp.sharpness](PermPaper4Barriers/GradExample.lean) 从差商构造全局恒等式，乘子恰为三次，四个块的配对全为 −1。未计算附带提及的 Brill 理想维数。

### 定理 6　一般 DVR 和 Smith 跳跃

**完成。** `Smith.lattice` 是分式域子空间与整格的真实交，`Smith.flat` 是其剩余域像。`Smith.saturated`、`Smith.recover`、`Smith.flat_mem`、`Smith.flat_rank` 证明饱和、分式域恢复、剩余域约化和维数保持。`Smith.jump_smith`、`Smith.source_diagonal`、`Smith.diagonal_powers` 通过 PID 的 Smith 基把非零非单位因子和正赋值联系起来。

`Smith.integral_space`、`Smith.permanent_space` 从实际迭代偏导识别子永久式支撑，`Smith.integralQuotient` 和 `Smith.quotient_apply` 给出自由商及投影。[SmithPhysical](PermPaper4Barriers/SmithPhysical.lean) 中的 `Smith.batch_jump`、`Smith.batch_increments`、`Smith.batch_prefix_iff` 对任意分式域分裂乘积批次给出 `zᶠ=z`、`cᶠ=c+τ`、`kᶠ+τ=k`、`kᶠ=k−τ`，以及任意两批之间的有符号整数差和从空批开始的前缀等价条件。覆盖度为真实交维数，增量未用自然数截断减法。

### 定理 7　平坦极限

[CurveCompletion](PermPaper4Barriers/CurveCompletion.lean) 同时处理两条曲线。对分式域子空间，`Curve.lattice` 取与多项式整点的交，`Curve.special` 取在零点约化后的张成。`Completion.specialSeries` 取 Laurent 级数子空间中所有幂级数整点的常数项张成。`Completion.extended` 从整格基的约化无关性证明两种特殊纤维相等，`Completion.extension_derivatives` 证明偏导空间与此扩域相容，`Completion.curveA_complete`、`Completion.curveB_complete` 分别实例化，故下列结论也在原稿的完备离散赋值模型中成立。

- **(1)(a) 已完成**　`CurveA.curveA_collision` 在 `K((t))` 上给出带权恒等式、各项因子无关和二次层维数 `n.choose 2`。未加权的每项都在 0 碰撞为行 0 的同一乘积，特化后一次层总维数为 `n < n²`。
- **(1)(b) 的全部反例范围已完成**　`CurveA.batch_eq` 证明实际迭代偏导张成与子乘积空间相等。`CurveA.target` 是三次齐次形式中永久式三次导数层对应的子空间。`CurveA.quotient_formula` 证明商投影秩加真实交维数等于平坦空间维数。取掩码集合 `A={0,1,2}`、`S=A∪{3}`、`T=A∪{7}`。这里的整数是对应符号子集的二进制编码，只用前三个正行。`CurveA.lifts`、`CurveA.independent_jets`、`CurveA.four_span` 构造整点并控制整个特殊纤维。`CurveA.cross_target` 证明混合项属于目标，`CurveA.two_row_vanish` 证明目标在两行测试上为零。`CurveA.marginal`、`CurveA.non_submodular` 和 `Completion.curveA_failure` 给出全体 `n ≥ 4` 的反例。

| 批次 | 真实三次层平坦商秩 |
|---|---|
| A、S、T | 各为 `3·C(n,3)` |
| S∪T | `4·C(n,3)` |

同一个掩码 7 的边际增量从 0 增至 `C(n,3)>0`。与原稿中使用较大下闭集的做法相比，这里只需五个不同掩码，且直接验证了 `k(S)+k(T)<k(S∪T)+k(S∩T)`。

- **(2) 中央层结论已完成**　`Curve.curveB_regular_limit_eq_perm` 构造多项式正则代表并证明其零点为永久式。`Curve.vandermonde_capacity_all_ge4`、`Curve.vandermonde_capacity_fails_at_3`、`Curve.actual_block_det`、`Curve.independent`、`Curve.generic_rank` 由反向多项式和 Vandermonde 行列式核对实际的非恒定矩阵。`CurveA.saturated_derivatives_B`、`CurveA.physical_defect_B`、`Completion.parent_B` 和 `Completion.curveB_failure` 给出所有 `n ≥ 4`、`j∈{⌊n/2⌋,⌈n/2⌉}` 的饱和秩 `G·C` 与 `D_*^flat = C(C−G) < 0`。
- **未覆盖**　(1)(b) 中 `n=3` 所有层的正向次模性，(1)(c) 跨层增量坍缩，(1)(d) 中央层反向正交失败及附带的非中央层例子。未把论文曲线数值表逐项单列为定理。

### 本库之外的部分

- 定理 1 的闭方法转移和定理 2(1) 的七类等价在本轮没有重新打包。冻结库原有证明范围保持不变。Han 的外部等式仍属外部输入。
- 附录命题 1 的高阶共享输出 Koszul 算子秩识别及命题 2 的格点桥接外幂秩没有在本库完成。已有冻结算术递推不能替代这两个算子秩计算。
- 定理 3 的临界尺度极限、定理 4 和定理 2(2) 的表示论缺口、定理 7 其余部分见上文。这里的展平与证书限制没有给出一般永久式普通精确 Chow 秩的新等式或更短分解。

## 全部源码定理的类型

签名取自最终编译环境中各常量的 `ConstantInfo.type`，用 Lean 的 `Meta.ppExpr` 打印。量词、类型类、输入假设和返回命题均保留。Lean 按通常记法省略可推断的隐式实参，`⋯` 代表类型内部的证明项，如 `Fin` 下标越界排除证明。源码链接指向具体声明，私有引理显示其内核全名。所有生成的辅助声明和每项依赖另见 [逐声明审计](REPLAY_AUDIT.txt)。

| 论文对应部分 | 数学模块 | 源码定理 | 重放声明 |
|---|---:|---:|---:|
| 定理 3 | 15 | 118 | 378 |
| 定理 4 | 3 | 66 | 182 |
| 定理 2(2) | 4 | 69 | 199 |
| 引理 4.1 及三次推论 | 3 | 22 | 75 |
| 定理 5 与 Example 1 | 7 | 97 | 240 |
| Remark 3 | 3 | 22 | 72 |
| 定理 6 | 6 | 59 | 168 |
| 定理 7 | 9 | 163 | 580 |
| 合计 | 50 | 616 | 1,894 |

### 定理 3　自由端点与带宽

<details>
<summary>PermPaper4Barriers.BandBlend · 6 条源码定理 · 14 个内核声明</summary>

[`PermPaper4Barriers.Band.restrict_eval`](PermPaper4Barriers/BandBlend.lean#L20)

```lean
PermPaper4Barriers.Band.restrict_eval :
∀ {I K : Type} [inst : Field K] {n : ℕ} (w : Fin n × I → K) (H : MvPolynomial I K) (t : Fin n → K),
  (MvPolynomial.eval t) (PermPaper4Barriers.Band.restrictSymbol w H) =
    (MvPolynomial.eval (PermPaper4Barriers.Band.blend w t)) H
```

[`PermPaper4Barriers.Band.blend_eval`](PermPaper4Barriers/BandBlend.lean#L26)

```lean
PermPaper4Barriers.Band.blend_eval :
∀ {I K : Type} [inst : Field K] {n : ℕ} (w : Fin n × I → K) (H : MvPolynomial I K) (t : Fin n → K),
  (MvPolynomial.eval w) (PermPaper4Barriers.Band.blendSymbol t H) =
    (MvPolynomial.eval (PermPaper4Barriers.Band.blend w t)) H
```

[`PermPaper4Barriers.Band.restrict_hom`](PermPaper4Barriers/BandBlend.lean#L32)

```lean
PermPaper4Barriers.Band.restrict_hom :
∀ {I K : Type} [inst : Field K] {n m : ℕ} (w : Fin n × I → K) {H : MvPolynomial I K},
  H.IsHomogeneous m → (PermPaper4Barriers.Band.restrictSymbol w H).IsHomogeneous m
```

[`PermPaper4Barriers.Band.blend_hom`](PermPaper4Barriers/BandBlend.lean#L39)

```lean
PermPaper4Barriers.Band.blend_hom :
∀ {I K : Type} [inst : Field K] {n m : ℕ} (t : Fin n → K) {H : MvPolynomial I K},
  H.IsHomogeneous m → (PermPaper4Barriers.Band.blendSymbol t H).IsHomogeneous m
```

[`PermPaper4Barriers.Band.extract_parametric`](PermPaper4Barriers/BandBlend.lean#L47)

```lean
PermPaper4Barriers.Band.extract_parametric :
∀ {I K : Type} [inst : Field K] {n m : ℕ} [CharZero K] {H : MvPolynomial I K},
  H.IsHomogeneous m →
    ∀ (d : Fin n →₀ ℕ),
      ∃ p,
        p.IsHomogeneous m ∧
          ∀ (w : Fin n × I → K),
            (MvPolynomial.eval w) p = (PermPaper4Barriers.Band.restrictSymbol w H).coeff d
```

[`PermPaper4Barriers.Band.eval_blend`](PermPaper4Barriers/BandBlend.lean#L79)

```lean
PermPaper4Barriers.Band.eval_blend :
∀ {I K : Type} [inst : Field K] {n : ℕ} [inst_1 : Fintype I] (w : Fin n × I → K) (x : I → K) (t : Fin n → K),
  (MvPolynomial.eval x) (PermPaper4Barriers.Grad.linear (PermPaper4Barriers.Band.blend w t)) =
    ∑ j, t j * (MvPolynomial.eval x) (PermPaper4Barriers.Grad.linear fun i => w (j, i))
```

</details>

<details>
<summary>PermPaper4Barriers.BandCoeff · 9 条源码定理 · 23 个内核声明</summary>

[`PermPaper4Barriers.Band.sq_apply`](PermPaper4Barriers/BandCoeff.lean#L18)

```lean
PermPaper4Barriers.Band.sq_apply :
∀ {n : ℕ} (t : Finset (Fin n)) (i : Fin n), (PermPaper4Barriers.Band.sqIdx t) i = if i ∈ t then 1 else 0
```

[`PermPaper4Barriers.Band.sq_support`](PermPaper4Barriers/BandCoeff.lean#L22)

```lean
PermPaper4Barriers.Band.sq_support :
∀ {n : ℕ} (t : Finset (Fin n)), (PermPaper4Barriers.Band.sqIdx t).support = t
```

[`PermPaper4Barriers.Band.sq_sum`](PermPaper4Barriers/BandCoeff.lean#L26)

```lean
PermPaper4Barriers.Band.sq_sum :
∀ {n : ℕ} (t : Finset (Fin n)), ((PermPaper4Barriers.Band.sqIdx t).sum fun x m => m) = t.card
```

[`PermPaper4Barriers.Band.sq_degree`](PermPaper4Barriers/BandCoeff.lean#L31)

```lean
PermPaper4Barriers.Band.sq_degree :
∀ {n : ℕ} (t : Finset (Fin n)), Finsupp.degree (PermPaper4Barriers.Band.sqIdx t) = t.card
```

[`PermPaper4Barriers.Band.sq_multinomial`](PermPaper4Barriers/BandCoeff.lean#L34)

```lean
PermPaper4Barriers.Band.sq_multinomial :
∀ {n : ℕ} (t : Finset (Fin n)), (PermPaper4Barriers.Band.sqIdx t).multinomial = t.card.factorial
```

[`PermPaper4Barriers.Band.sq_prod`](PermPaper4Barriers/BandCoeff.lean#L42)

```lean
PermPaper4Barriers.Band.sq_prod :
∀ {n : ℕ} {R : Type u_1} [inst : CommMonoid R] (t : Finset (Fin n)) (a : Fin n → R),
  ((PermPaper4Barriers.Band.sqIdx t).prod fun i m => a i ^ m) = ∏ i ∈ t, a i
```

[`PermPaper4Barriers.Band.sq_coeff_mul`](PermPaper4Barriers/BandCoeff.lean#L48)

```lean
PermPaper4Barriers.Band.sq_coeff_mul :
∀ {K : Type} [inst : Field K] {n : ℕ} (t : Finset (Fin n)) (P Q : MvPolynomial (Fin n) K),
  (P * Q).coeff (PermPaper4Barriers.Band.sqIdx t) =
    ∑ u ∈ t.powerset,
      P.coeff (PermPaper4Barriers.Band.sqIdx u) * Q.coeff (PermPaper4Barriers.Band.sqIdx (t \ u))
```

[`PermPaper4Barriers.Band.sq_coeff_hom`](PermPaper4Barriers/BandCoeff.lean#L81)

```lean
PermPaper4Barriers.Band.sq_coeff_hom :
∀ {K : Type} [inst : Field K] {n k : ℕ} (t : Finset (Fin n)) (P Q : MvPolynomial (Fin n) K),
  P.IsHomogeneous k →
    (P * Q).coeff (PermPaper4Barriers.Band.sqIdx t) =
      ∑ u,
        P.coeff (PermPaper4Barriers.Band.sqIdx ↑u) *
          if ↑u ⊆ t then Q.coeff (PermPaper4Barriers.Band.sqIdx (t \ ↑u)) else 0
```

[`PermPaper4Barriers.Band.sq_coeff_triple`](PermPaper4Barriers/BandCoeff.lean#L102)

```lean
PermPaper4Barriers.Band.sq_coeff_triple :
∀ {K : Type} [inst : Field K] {n k l : ℕ} (P Q H : MvPolynomial (Fin n) K),
  P.IsHomogeneous k →
    Q.IsHomogeneous l →
      (P * Q * H).coeff (PermPaper4Barriers.Band.sqIdx Finset.univ) =
        ∑ t,
          ∑ u,
            P.coeff (PermPaper4Barriers.Band.sqIdx ↑t) * Q.coeff (PermPaper4Barriers.Band.sqIdx ↑u) *
              if Disjoint ↑t ↑u then H.coeff (PermPaper4Barriers.Band.sqIdx (Finset.univ \ (↑t ∪ ↑u))) else 0
```

</details>

<details>
<summary>PermPaper4Barriers.BandCut · 5 条源码定理 · 17 个内核声明</summary>

[`PermPaper4Barriers.Band.factor`](PermPaper4Barriers/BandCut.lean#L20)

```lean
PermPaper4Barriers.Band.factor :
∀ {K A B J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] {n : ℕ}
  (Y : PermPaper4Barriers.Band.Sign n → Matrix B J K) (M : PermPaper4Barriers.Band.Sign n → Matrix J J K)
  (X : PermPaper4Barriers.Band.Sign n → Matrix J A K),
  (PermPaper4Barriers.Band.signed n fun s => Y s * (M s)⁻¹ * X s) =
    PermPaper4Barriers.Band.output n Y * PermPaper4Barriers.Band.input n M X
```

[`PermPaper4Barriers.Band.column_loss`](PermPaper4Barriers/BandCut.lean#L32)

```lean
PermPaper4Barriers.Band.column_loss :
∀ {K B J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] {n : ℕ}
  (Y : PermPaper4Barriers.Band.Sign n → Matrix B J K) (k : J → ℕ),
  (∀ (b : B) (j : J), k j ≤ n ∧ PermPaper4Barriers.Band.Low n (n - k j) fun s => Y s b j) →
    PermPaper4Barriers.Band.output n Y * PermPaper4Barriers.Band.modes K n k = 0
```

[`PermPaper4Barriers.Band.row_loss`](PermPaper4Barriers/BandCut.lean#L43)

```lean
PermPaper4Barriers.Band.row_loss :
∀ {K A J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] {n : ℕ}
  (X : PermPaper4Barriers.Band.Sign n → Matrix J A K) (M : PermPaper4Barriers.Band.Sign n → Matrix J J K)
  (l : J → ℕ),
  (∀ (s : PermPaper4Barriers.Band.Sign n), (M s).det ≠ 0) →
    (∀ (j : J) (a : A), l j ≤ n ∧ PermPaper4Barriers.Band.Low n (n - l j) fun s => X s j a) →
      (PermPaper4Barriers.Band.modes K n l).transpose * PermPaper4Barriers.Band.glue n M *
          PermPaper4Barriers.Band.input n M X =
        0
```

[`PermPaper4Barriers.Band.two_sided`](PermPaper4Barriers/BandCut.lean#L59)

```lean
PermPaper4Barriers.Band.two_sided :
∀ {K A B J : Type} [inst : Field K] [inst_1 : Fintype A] [inst_2 : Fintype J] [inst_3 : DecidableEq J] {n : ℕ}
  [CharZero K],
  1 ≤ n →
    ∀ (Y : PermPaper4Barriers.Band.Sign n → Matrix B J K) (M : PermPaper4Barriers.Band.Sign n → Matrix J J K)
      (X : PermPaper4Barriers.Band.Sign n → Matrix J A K) (k l : J → ℕ),
      (∀ (s : PermPaper4Barriers.Band.Sign n), (M s).det ≠ 0) →
        (∀ (b : B) (j : J), k j ≤ n ∧ PermPaper4Barriers.Band.Low n (n - k j) fun s => Y s b j) →
          (∀ (j : J) (a : A), l j ≤ n ∧ PermPaper4Barriers.Band.Low n (n - l j) fun s => X s j a) →
            (∀ (i j : J),
                (∀ (s : PermPaper4Barriers.Band.Sign n), M s i j = 0) ∨
                  k j + l i ≤ n ∧ PermPaper4Barriers.Band.Low n (n - k j - l i) fun s => M s i j) →
              (PermPaper4Barriers.Band.signed n fun s => Y s * (M s)⁻¹ * X s).rank +
                    ∑ j, PermPaper4Barriers.Band.loss n (k j) +
                  ∑ j, PermPaper4Barriers.Band.loss n (l j) ≤
                2 ^ (n - 1) * Fintype.card J
```

[`PermPaper4Barriers.Band.band_cut`](PermPaper4Barriers/BandCut.lean#L73)

```lean
PermPaper4Barriers.Band.band_cut :
∀ {K A B J : Type} [inst : Field K] [inst_1 : Fintype A] [inst_2 : Fintype J] [inst_3 : DecidableEq J]
  {n a : ℕ} [CharZero K],
  1 ≤ n →
    a ≤ n →
      ∀ (Y : PermPaper4Barriers.Band.Sign n → Matrix B J K)
        (M : PermPaper4Barriers.Band.Sign n → Matrix J J K)
        (X : PermPaper4Barriers.Band.Sign n → Matrix J A K) (k l : J → ℕ),
        (∀ (s : PermPaper4Barriers.Band.Sign n), (M s).det ≠ 0) →
          (∀ (b : B) (j : J), k j ≤ n ∧ PermPaper4Barriers.Band.Low n (n - k j) fun s => Y s b j) →
            (∀ (j : J) (a : A), l j ≤ n ∧ PermPaper4Barriers.Band.Low n (n - l j) fun s => X s j a) →
              (∀ (i j : J),
                  (∀ (s : PermPaper4Barriers.Band.Sign n), M s i j = 0) ∨
                    n ≤ k j + l i + a ∧
                      k j + l i ≤ n ∧ PermPaper4Barriers.Band.Low n (n - k j - l i) fun s => M s i j) →
                (PermPaper4Barriers.Band.signed n fun s => Y s * (M s)⁻¹ * X s).rank ≤
                  PermPaper4Barriers.Band.U n a * Fintype.card J
```

</details>

<details>
<summary>PermPaper4Barriers.BandEndpoint · 13 条源码定理 · 30 个内核声明</summary>

[`PermPaper4Barriers.Band.face_parametric`](PermPaper4Barriers/BandEndpoint.lean#L41)

```lean
PermPaper4Barriers.Band.face_parametric :
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {n m : ℕ} [CharZero K] (s : { t // t.card = m })
  (l : Module.Dual K (PermPaper4Barriers.Grad.Forms I K m)),
  ∃ p,
    p.IsHomogeneous m ∧
      ∀ (w : Fin n × I → K), (MvPolynomial.eval w) p = l (PermPaper4Barriers.Band.faceProduct s w)
```

[`PermPaper4Barriers.Band.endpoint_homogeneous`](PermPaper4Barriers/BandEndpoint.lean#L70)

```lean
PermPaper4Barriers.Band.endpoint_homogeneous :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K)
  (i : PermPaper4Barriers.Band.Face n k) (a : (u : U) × A u),
  (PermPaper4Barriers.Band.endpoint n k e i a).IsHomogeneous (k i.fst)
```

[`PermPaper4Barriers.Band.endpoint_degree`](PermPaper4Barriers/BandEndpoint.lean#L74)

```lean
PermPaper4Barriers.Band.endpoint_degree :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K)
  (i : PermPaper4Barriers.Band.Face n k) (a : (u : U) × A u),
  (PermPaper4Barriers.Band.endpoint n k e i a).totalDegree ≤ k i.fst
```

[`PermPaper4Barriers.Band.endpoint_eval`](PermPaper4Barriers/BandEndpoint.lean#L78)

```lean
PermPaper4Barriers.Band.endpoint_eval :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K) (w : Fin n × I → K)
  (i : PermPaper4Barriers.Band.Face n k) (a : (u : U) × A u),
  PermPaper4Barriers.Band.atFrame (PermPaper4Barriers.Band.endpoint n k e) w i a =
    (PermPaper4Barriers.Band.faceEntry k e i.fst a) (PermPaper4Barriers.Band.faceProduct i.snd w)
```

[`PermPaper4Barriers.Band.endpoint_same`](PermPaper4Barriers/BandEndpoint.lean#L82)

```lean
PermPaper4Barriers.Band.endpoint_same :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K) (w : Fin n × I → K)
  (u : U) (s : { t // t.card = k u }) (a : A u),
  PermPaper4Barriers.Band.atFrame (PermPaper4Barriers.Band.endpoint n k e) w ⟨u, s⟩ ⟨u, a⟩ =
    (e u) (PermPaper4Barriers.Band.faceProduct s w) a
```

[`PermPaper4Barriers.Band.endpoint_other`](PermPaper4Barriers/BandEndpoint.lean#L88)

```lean
PermPaper4Barriers.Band.endpoint_other :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K) (w : Fin n × I → K)
  {u v : U},
  v ≠ u →
    ∀ (s : { t // t.card = k u }) (a : A v),
      PermPaper4Barriers.Band.atFrame (PermPaper4Barriers.Band.endpoint n k e) w ⟨u, s⟩ ⟨v, a⟩ = 0
```

[`PermPaper4Barriers.Band.coordinate_linear`](PermPaper4Barriers/BandEndpoint.lean#L104)

```lean
PermPaper4Barriers.Band.coordinate_linear :
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} (q : Fin n ↪ I) (j : Fin n),
  (PermPaper4Barriers.Grad.linear fun i => PermPaper4Barriers.Band.coordinateFrame K q (j, i)) =
    MvPolynomial.X (q j)
```

[`PermPaper4Barriers.Band.coordinate_product`](PermPaper4Barriers/BandEndpoint.lean#L110)

```lean
PermPaper4Barriers.Band.coordinate_product :
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {n m : ℕ} (q : Fin n ↪ I) (s : { t // t.card = m }),
  ↑(PermPaper4Barriers.Band.faceProduct s (PermPaper4Barriers.Band.coordinateFrame K q)) =
    ∏ j ∈ ↑s, MvPolynomial.X (q j)
```

[`PermPaper4Barriers.Band.indicator_product`](PermPaper4Barriers/BandEndpoint.lean#L116)

```lean
PermPaper4Barriers.Band.indicator_product :
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {n m : ℕ} (q : Fin n ↪ I) (s t : { t // t.card = m }),
  (PermPaper4Barriers.Grad.point (PermPaper4Barriers.Band.facePoint K q ↑s))
      (PermPaper4Barriers.Band.faceProduct t (PermPaper4Barriers.Band.coordinateFrame K q)) =
    if s = t then 1 else 0
```

[`PermPaper4Barriers.Band.pick_same`](PermPaper4Barriers/BandEndpoint.lean#L141)

```lean
PermPaper4Barriers.Band.pick_same :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K) (w : Fin n × I → K)
  (u : U) (s : { t // t.card = k u }),
  (PermPaper4Barriers.Band.pickBlock K A u)
      ((PermPaper4Barriers.Band.atFrame (PermPaper4Barriers.Band.endpoint n k e) w).row ⟨u, s⟩) =
    (e u) (PermPaper4Barriers.Band.faceProduct s w)
```

[`PermPaper4Barriers.Band.pick_other`](PermPaper4Barriers/BandEndpoint.lean#L147)

```lean
PermPaper4Barriers.Band.pick_other :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K) (w : Fin n × I → K)
  {u v : U},
  v ≠ u →
    ∀ (s : { t // t.card = k u }),
      (PermPaper4Barriers.Band.pickBlock K A v)
          ((PermPaper4Barriers.Band.atFrame (PermPaper4Barriers.Band.endpoint n k e) w).row ⟨u, s⟩) =
        0
```

[`PermPaper4Barriers.Band.endpoint_independent`](PermPaper4Barriers/BandEndpoint.lean#L153)

```lean
PermPaper4Barriers.Band.endpoint_independent :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K) (q : Fin n ↪ I),
  LinearIndependent K
    (PermPaper4Barriers.Band.atFrame (PermPaper4Barriers.Band.endpoint n k e)
        (PermPaper4Barriers.Band.coordinateFrame K q)).row
```

[`PermPaper4Barriers.Band.endpoint_full`](PermPaper4Barriers/BandEndpoint.lean#L167)

```lean
PermPaper4Barriers.Band.endpoint_full :
∀ {K I U : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} {A : U → Type} [inst_2 : CharZero K]
  (k : U → ℕ) (e : (u : U) → PermPaper4Barriers.Grad.Forms I K (k u) ≃ₗ[K] A u → K) [inst_3 : Fintype U]
  [inst_4 : (u : U) → Fintype (A u)] (q : Fin n ↪ I),
  ∃ w,
    (PermPaper4Barriers.Band.atFrame (PermPaper4Barriers.Band.endpoint n k e) w).rank =
      Fintype.card (PermPaper4Barriers.Band.Face n k)
```

</details>

<details>
<summary>PermPaper4Barriers.BandFourier · 11 条源码定理 · 29 个内核声明</summary>

[`PermPaper4Barriers.Band.short_card`](PermPaper4Barriers/BandFourier.lean#L18)

```lean
PermPaper4Barriers.Band.short_card :
∀ (n k : ℕ), 1 ≤ n → Fintype.card (PermPaper4Barriers.Band.Short n k) = PermPaper4Barriers.Band.loss n k
```

[`PermPaper4Barriers.Band.charPoly_degree`](PermPaper4Barriers/BandFourier.lean#L52)

```lean
PermPaper4Barriers.Band.charPoly_degree :
∀ (K : Type) [inst : Field K] {n : ℕ} (t : Finset (Fin (n - 1))),
  (PermPaper4Barriers.Band.charPoly K t).totalDegree ≤ t.card
```

[`PermPaper4Barriers.Band.eval_charPoly`](PermPaper4Barriers/BandFourier.lean#L63)

```lean
PermPaper4Barriers.Band.eval_charPoly :
∀ (K : Type) [inst : Field K] {n : ℕ} (t : Finset (Fin (n - 1))) (s : PermPaper4Barriers.Band.Sign n),
  (MvPolynomial.eval (PermPaper4Barriers.Band.bit K s)) (PermPaper4Barriers.Band.charPoly K t) =
    PermPaper4Barriers.Band.chi K t s
```

[`PermPaper4Barriers.Band.bit_toggle`](PermPaper4Barriers/BandFourier.lean#L71)

```lean
PermPaper4Barriers.Band.bit_toggle :
∀ (K : Type) [inst : Field K] {n : ℕ} (i : Fin (n - 1)) (s : PermPaper4Barriers.Band.Sign n),
  PermPaper4Barriers.Band.bit K (PermPaper4Barriers.Band.toggle i s) i = -PermPaper4Barriers.Band.bit K s i
```

[`PermPaper4Barriers.Band.bit_stable`](PermPaper4Barriers/BandFourier.lean#L75)

```lean
PermPaper4Barriers.Band.bit_stable :
∀ (K : Type) [inst : Field K] {n : ℕ} {i j : Fin (n - 1)},
  j ≠ i →
    ∀ (s : PermPaper4Barriers.Band.Sign n),
      PermPaper4Barriers.Band.bit K (PermPaper4Barriers.Band.toggle i s) j = PermPaper4Barriers.Band.bit K s j
```

[`PermPaper4Barriers.Band.chi_toggle`](PermPaper4Barriers/BandFourier.lean#L79)

```lean
PermPaper4Barriers.Band.chi_toggle :
∀ (K : Type) [inst : Field K] {n : ℕ} {t : Finset (Fin (n - 1))} {i : Fin (n - 1)},
  i ∈ t →
    ∀ (s : PermPaper4Barriers.Band.Sign n),
      PermPaper4Barriers.Band.chi K t (PermPaper4Barriers.Band.toggle i s) =
        -PermPaper4Barriers.Band.chi K t s
```

[`PermPaper4Barriers.Band.chi_stable`](PermPaper4Barriers/BandFourier.lean#L86)

```lean
PermPaper4Barriers.Band.chi_stable :
∀ (K : Type) [inst : Field K] {n : ℕ} {t : Finset (Fin (n - 1))} {i : Fin (n - 1)},
  i ∉ t →
    ∀ (s : PermPaper4Barriers.Band.Sign n),
      PermPaper4Barriers.Band.chi K t (PermPaper4Barriers.Band.toggle i s) = PermPaper4Barriers.Band.chi K t s
```

[`PermPaper4Barriers.Band.sign_cancel`](PermPaper4Barriers/BandFourier.lean#L90)

```lean
PermPaper4Barriers.Band.sign_cancel :
∀ (K : Type) [inst : Field K] {n : ℕ} (i : Fin (n - 1)) (f : PermPaper4Barriers.Band.Sign n → K),
  (∀ (s : PermPaper4Barriers.Band.Sign n), f (PermPaper4Barriers.Band.toggle i s) = -f s) → ∑ s, f s = 0
```

[`PermPaper4Barriers.Band.chi_self`](PermPaper4Barriers/BandFourier.lean#L101)

```lean
PermPaper4Barriers.Band.chi_self :
∀ (K : Type) [inst : Field K] {n : ℕ} (t : Finset (Fin (n - 1))) (s : PermPaper4Barriers.Band.Sign n),
  PermPaper4Barriers.Band.chi K t s * PermPaper4Barriers.Band.chi K t s = 1
```

[`PermPaper4Barriers.Band.chi_orth`](PermPaper4Barriers/BandFourier.lean#L108)

```lean
PermPaper4Barriers.Band.chi_orth :
∀ (K : Type) [inst : Field K] {n : ℕ} (t u : Finset (Fin (n - 1))),
  ∑ s, PermPaper4Barriers.Band.chi K t s * PermPaper4Barriers.Band.chi K u s =
    if t = u then 2 ^ (n - 1) else 0
```

[`PermPaper4Barriers.Band.low_zero`](PermPaper4Barriers/BandFourier.lean#L122)

```lean
PermPaper4Barriers.Band.low_zero :
∀ {K : Type} [inst : Field K] {n : ℕ} (p : MvPolynomial (Fin (n - 1)) K),
  p.totalDegree + 2 ≤ n →
    ∑ s,
        PermPaper4Barriers.Band.chi K Finset.univ s *
          (MvPolynomial.eval (PermPaper4Barriers.Band.bit K s)) p =
      0
```

</details>

<details>
<summary>PermPaper4Barriers.BandGeneric · 10 条源码定理 · 18 个内核声明</summary>

[`PermPaper4Barriers.Band.framePoly_degree`](PermPaper4Barriers/BandGeneric.lean#L22)

```lean
PermPaper4Barriers.Band.framePoly_degree :
∀ {K I : Type} [inst : Field K] {n : ℕ} (p : PermPaper4Barriers.Band.Param n I → K) (i : I),
  (PermPaper4Barriers.Band.framePoly n p i).totalDegree ≤ 1
```

[`PermPaper4Barriers.Band.aff_degree`](PermPaper4Barriers/BandGeneric.lean#L28)

```lean
PermPaper4Barriers.Band.aff_degree :
∀ {K I D : Type} [inst : Field K] (q : MvPolynomial I K) (g : I → MvPolynomial D K),
  (∀ (i : I), (g i).totalDegree ≤ 1) → ((MvPolynomial.aeval g) q).totalDegree ≤ q.totalDegree
```

[`PermPaper4Barriers.Band.subst_eval`](PermPaper4Barriers/BandGeneric.lean#L41)

```lean
PermPaper4Barriers.Band.subst_eval :
∀ {K I D : Type} [inst : Field K] (g : I → MvPolynomial D K) (x : D → K) (q : MvPolynomial I K),
  (MvPolynomial.eval x) ((MvPolynomial.aeval g) q) =
    (MvPolynomial.eval fun i => (MvPolynomial.eval x) (g i)) q
```

[`PermPaper4Barriers.Band.frame_low`](PermPaper4Barriers/BandGeneric.lean#L46)

```lean
PermPaper4Barriers.Band.frame_low :
∀ {K I : Type} [inst : Field K] {n : ℕ} (p : PermPaper4Barriers.Band.Param n I → K) {d : ℕ}
  (q : MvPolynomial I K),
  q.totalDegree ≤ d →
    PermPaper4Barriers.Band.Low n d fun s => (MvPolynomial.eval (PermPaper4Barriers.Band.frame n p s)) q
```

[`PermPaper4Barriers.Band.at_mul`](PermPaper4Barriers/BandGeneric.lean#L56)

```lean
PermPaper4Barriers.Band.at_mul :
∀ {K A B I J : Type} [inst : Field K] [inst_1 : Fintype J] (Y : Matrix B J (MvPolynomial I K))
  (X : Matrix J A (MvPolynomial I K)) (w : I → K),
  PermPaper4Barriers.Band.atFrame (Y * X) w =
    PermPaper4Barriers.Band.atFrame Y w * PermPaper4Barriers.Band.atFrame X w
```

[`PermPaper4Barriers.Band.maximum`](PermPaper4Barriers/BandGeneric.lean#L62)

```lean
PermPaper4Barriers.Band.maximum :
∀ {K A B I : Type} [inst : Field K] [inst_1 : Fintype A] (M : Matrix B A (MvPolynomial I K)),
  ∃ w, ∀ (y : I → K), (PermPaper4Barriers.Band.atFrame M y).rank ≤ (PermPaper4Barriers.Band.atFrame M w).rank
```

[`PermPaper4Barriers.Band.nonzero_point`](PermPaper4Barriers/BandGeneric.lean#L74)

```lean
PermPaper4Barriers.Band.nonzero_point :
∀ {K I : Type} [inst : Field K] [Infinite K] {p : MvPolynomial I K}, p ≠ 0 → ∃ w, (MvPolynomial.eval w) p ≠ 0
```

[`PermPaper4Barriers.Band.meet`](PermPaper4Barriers/BandGeneric.lean#L78)

```lean
PermPaper4Barriers.Band.meet :
∀ {K I : Type} [inst : Field K] [Infinite K] {P Q : (I → K) → Prop},
  (∃ p, p ≠ 0 ∧ ∀ (w : I → K), (MvPolynomial.eval w) p ≠ 0 → P w) →
    (∃ q, q ≠ 0 ∧ ∀ (w : I → K), (MvPolynomial.eval w) q ≠ 0 → Q w) → ∃ w, P w ∧ Q w
```

[`PermPaper4Barriers.Band.rank_open`](PermPaper4Barriers/BandGeneric.lean#L91)

```lean
PermPaper4Barriers.Band.rank_open :
∀ {K A B I : Type} [inst : Field K] [inst_1 : Fintype A] [Fintype B] (M : Matrix B A (MvPolynomial I K))
  (w : I → K),
  ∃ p,
    p ≠ 0 ∧
      ∀ (y : I → K),
        (MvPolynomial.eval y) p ≠ 0 →
          (PermPaper4Barriers.Band.atFrame M w).rank ≤ (PermPaper4Barriers.Band.atFrame M y).rank
```

[`PermPaper4Barriers.Band.common_frame`](PermPaper4Barriers/BandGeneric.lean#L96)

```lean
PermPaper4Barriers.Band.common_frame :
∀ {K A B I : Type} [inst : Field K] {n : ℕ} [Infinite K] [inst_2 : Fintype A] [Fintype B]
  (M : Matrix B A (MvPolynomial I K)) (p : PermPaper4Barriers.Band.Param n I → K) (q : MvPolynomial I K),
  q ≠ 0 →
    ∃ y,
      (PermPaper4Barriers.Band.signed n fun s =>
              PermPaper4Barriers.Band.atFrame M (PermPaper4Barriers.Band.frame n p s)).rank ≤
          (PermPaper4Barriers.Band.signed n fun s =>
              PermPaper4Barriers.Band.atFrame M (PermPaper4Barriers.Band.frame n y s)).rank ∧
        ∀ (s : PermPaper4Barriers.Band.Sign n),
          (MvPolynomial.eval (PermPaper4Barriers.Band.frame n y s)) q ≠ 0
```

</details>

<details>
<summary>PermPaper4Barriers.BandGlynn · 10 条源码定理 · 48 个内核声明</summary>

[`PermPaper4Barriers.Band.glynnSign_val_zero`](PermPaper4Barriers/BandGlynn.lean#L21)

```lean
PermPaper4Barriers.Band.glynnSign_val_zero :
∀ {n : ℕ} (σ : Fin (n - 1) → Bool) (r : Fin n), ↑r = 0 → PermPaper4Barriers.Band.glynnSign n σ r = 1
```

[`PermPaper4Barriers.Band.glynnSign_val_pos`](PermPaper4Barriers/BandGlynn.lean#L26)

```lean
PermPaper4Barriers.Band.glynnSign_val_pos :
∀ {n : ℕ} (σ : Fin (n - 1) → Bool) (r : Fin n) (hr : ↑r ≠ 0),
  PermPaper4Barriers.Band.glynnSign n σ r = if σ ⟨↑r - 1, ⋯⟩ = Bool.true then -1 else 1
```

[`PermPaper4Barriers.Band.prod_glynnSign_eq_pow_count`](PermPaper4Barriers/BandGlynn.lean#L31)

```lean
PermPaper4Barriers.Band.prod_glynnSign_eq_pow_count :
∀ {n : ℕ} (σ : Fin (n - 1) → Bool) (f : Fin n → Fin n),
  ∏ c, PermPaper4Barriers.Band.glynnSign n σ (f c) =
    ∏ k, (if σ k = Bool.true then -1 else 1) ^ {c | ↑(f c) = ↑k + 1}.card
```

[`PermPaper4Barriers.Band.sum_bool_pow_parity`](PermPaper4Barriers/BandGlynn.lean#L98)

```lean
PermPaper4Barriers.Band.sum_bool_pow_parity :
∀ (m : ℕ), ∑ b, (if b = Bool.true then -1 else 1) ^ (m + 1) = if Odd m then 2 else 0
```

[`PermPaper4Barriers.Band.all_pos_rows_odd_iff_bijective`](PermPaper4Barriers/BandGlynn.lean#L113)

```lean
PermPaper4Barriers.Band.all_pos_rows_odd_iff_bijective :
∀ {n : ℕ} (f : Fin n → Fin n), (∀ (k : Fin (n - 1)), Odd {c | ↑(f c) = ↑k + 1}.card) ↔ Function.Bijective f
```

[`PermPaper4Barriers.Band.glynn_weight_int`](PermPaper4Barriers/BandGlynn.lean#L235)

```lean
PermPaper4Barriers.Band.glynn_weight_int :
∀ (n : ℕ) (f : Fin n → Fin n),
  ∑ σ, PermPaper4Barriers.Band.glynnParity n σ * ∏ c, PermPaper4Barriers.Band.glynnSign n σ (f c) =
    2 ^ (n - 1) * if Function.Bijective f then 1 else 0
```

[`PermPaper4Barriers.Band.glynn_weight`](PermPaper4Barriers/BandGlynn.lean#L285)

```lean
PermPaper4Barriers.Band.glynn_weight :
∀ (K : Type) [inst : Field K] (n : ℕ) (f : Fin n → Fin n),
  ∑ s, PermPaper4Barriers.Band.chi K Finset.univ s * ∏ c, ↑(PermPaper4Barriers.Band.glynnSign n s (f c)) =
    if Function.Bijective f then 2 ^ (n - 1) else 0
```

[`PermPaper4Barriers.Band.grid_expand`](PermPaper4Barriers/BandGlynn.lean#L291)

```lean
PermPaper4Barriers.Band.grid_expand :
∀ (K : Type) [inst : Field K] (n : ℕ) (s : PermPaper4Barriers.Band.Sign n),
  ↑(PermPaper4Barriers.Grad.splitForm (PermPaper4Barriers.Band.grid K n s)) =
    ∑ f, MvPolynomial.C (∏ c, ↑(PermPaper4Barriers.Band.glynnSign n s (f c))) * ∏ c, MvPolynomial.X (f c, c)
```

[`PermPaper4Barriers.Band.permanent_maps`](PermPaper4Barriers/BandGlynn.lean#L306)

```lean
PermPaper4Barriers.Band.permanent_maps :
∀ (K : Type) [inst : Field K] (n : ℕ),
  PermPaper4Barriers.Band.permanent K n = ∑ f with Function.Bijective f, ∏ c, MvPolynomial.X (f c, c)
```

[`PermPaper4Barriers.Band.glynn`](PermPaper4Barriers/BandGlynn.lean#L318)

```lean
PermPaper4Barriers.Band.glynn :
∀ (K : Type) [inst : Field K] (n : ℕ),
  ∑ s,
      PermPaper4Barriers.Band.chi K Finset.univ s •
        ↑(PermPaper4Barriers.Grad.splitForm (PermPaper4Barriers.Band.grid K n s)) =
    2 ^ (n - 1) • PermPaper4Barriers.Band.permanent K n
```

</details>

<details>
<summary>PermPaper4Barriers.BandLimit · 11 条源码定理 · 59 个内核声明</summary>

[`PermPaper4Barriers.Band.loss_zero`](PermPaper4Barriers/BandLimit.lean#L12)

```lean
PermPaper4Barriers.Band.loss_zero :
∀ (n : ℕ), PermPaper4Barriers.Band.loss n 0 = 0 ∧ PermPaper4Barriers.Band.loss n 1 = 0
```

[`PermPaper4Barriers.Band.loss_step`](PermPaper4Barriers/BandLimit.lean#L14)

```lean
PermPaper4Barriers.Band.loss_step :
∀ {n k : ℕ},
  k < n → PermPaper4Barriers.Band.loss n (k + 2) = PermPaper4Barriers.Band.loss n (k + 1) + (n - 1).choose k
```

[`PermPaper4Barriers.Band.choose_toward`](PermPaper4Barriers/BandLimit.lean#L22)

```lean
PermPaper4Barriers.Band.choose_toward :
∀ {i j m : ℕ}, i ≤ j → i + j ≤ m → m.choose i ≤ m.choose j
```

[`PermPaper4Barriers.Band.balance`](PermPaper4Barriers/BandLimit.lean#L33)

```lean
PermPaper4Barriers.Band.balance :
∀ {n k d : ℕ},
  d ≤ k →
    k + k ≤ n →
      2 * PermPaper4Barriers.Band.loss n k ≤
        PermPaper4Barriers.Band.loss n (k - d) + PermPaper4Barriers.Band.loss n (k + d)
```

[`PermPaper4Barriers.Band.centered`](PermPaper4Barriers/BandLimit.lean#L49)

```lean
PermPaper4Barriers.Band.centered :
∀ {n k a : ℕ},
  1 ≤ n → k + k + a = n → PermPaper4Barriers.Band.U n a + 2 * PermPaper4Barriers.Band.loss n k = 2 ^ (n - 1)
```

[`PermPaper4Barriers.Band.single_sqrt`](PermPaper4Barriers/BandLimit.lean#L67)

```lean
PermPaper4Barriers.Band.single_sqrt :
∀ {n : ℕ},
  12 ≤ n →
    have j := n / 2 - ((n - 1).sqrt + 1);
    2 ≤ j ∧
      PermPaper4Barriers.Band.U n (n - 2 * j) = 2 ^ (n - 1) - 2 * PermPaper4Barriers.Band.loss n j ∧
        PermPaper4Barriers.Band.U n (n - 2 * j) ≤ 2 ^ (n - 1) - 2
```

[`PermPaper4Barriers.Band.central_step`](PermPaper4Barriers/BandLimit.lean#L80)

```lean
PermPaper4Barriers.Band.central_step :
∀ (n : ℕ), PermPaper4Barriers.Band.central (n + 1) ≤ 2 * PermPaper4Barriers.Band.central n
```

[`PermPaper4Barriers.Band.central_decay`](PermPaper4Barriers/BandLimit.lean#L92)

```lean
PermPaper4Barriers.Band.central_decay :
∀ (m : ℕ), (m + 1) * m.centralBinom ^ 2 ≤ (4 ^ m) ^ 2
```

[`PermPaper4Barriers.Band.central_decay'`](PermPaper4Barriers/BandLimit.lean#L105)

```lean
PermPaper4Barriers.Band.central_decay' :
∀ (n : ℕ), (n + 1) * PermPaper4Barriers.Band.central n ^ 2 ≤ 2 * (2 ^ n) ^ 2
```

[`PermPaper4Barriers.Band.decay`](PermPaper4Barriers/BandLimit.lean#L120)

```lean
PermPaper4Barriers.Band.decay :
∀ (a : ℕ → ℕ),
  Filter.Tendsto (fun n => ↑(a n) / √↑n) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n => ↑(PermPaper4Barriers.Band.U n (a n)) / 2 ^ (n - 1)) Filter.atTop (nhds 0)
```

[`PermPaper4Barriers.Band.rank_below`](PermPaper4Barriers/BandLimit.lean#L152)

```lean
PermPaper4Barriers.Band.rank_below :
∀ {n a : ℕ} {K : Type} [inst : Field K] [CharZero K] {S T : Type} [inst_2 : Fintype S] [Fintype T]
  {E : S → Type} {F : T → Type} [inst_4 : (u : S) → Fintype (E u)] [(v : T) → Fintype (F v)] {k : S → ℕ}
  {l : T → ℕ}
  {e : (u : S) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (k u) ≃ₗ[K] E u → K}
  {f : (v : T) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (l v) ≃ₗ[K] F v → K}
  {N :
    PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K]
      Matrix ((v : T) × F v) ((u : S) × E u) K}
  {H : T → S → MvPolynomial (PermPaper4Barriers.Band.Cell n) K},
  PermPaper4Barriers.Band.Symbol k l e f N H a →
    a + 3 ≤ n →
      N ≠ 0 →
        PermPaper4Barriers.Band.quotient N ≤ ↑(PermPaper4Barriers.Band.U n a) ∧
          PermPaper4Barriers.Band.U n a ≤ 2 ^ (n - 1) - 1 ∧ PermPaper4Barriers.Band.quotient N < 2 ^ (n - 1)
```

</details>

<details>
<summary>PermPaper4Barriers.BandLinear · 7 条源码定理 · 9 个内核声明</summary>

[`PermPaper4Barriers.Band.pivots`](PermPaper4Barriers/BandLinear.lean#L28)

```lean
PermPaper4Barriers.Band.pivots :
∀ {K V ι : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : _root_.Module K V]
  [FiniteDimensional K V] [Fintype ι] (u : V →ₗ[K] ι → K),
  Function.Injective ⇑u → ∃ B, B.card = Module.finrank K V ∧ Function.Bijective fun x i => u x ↑i
```

[`PermPaper4Barriers.Band.minor`](PermPaper4Barriers/BandLinear.lean#L58)

```lean
PermPaper4Barriers.Band.minor :
∀ {K A B : Type} [inst : Field K] [inst_1 : Fintype A] [Fintype B] (M : Matrix B A K),
  ∃ r c, Function.Injective c ∧ (M.submatrix r c).det ≠ 0
```

[`PermPaper4Barriers.Band.minor_le`](PermPaper4Barriers/BandLinear.lean#L85)

```lean
PermPaper4Barriers.Band.minor_le :
∀ {K A B : Type} [inst : Field K] [inst_1 : Fintype A] {l : ℕ} {M : Matrix B A K} {r : Fin l → B}
  {c : Fin l → A}, (M.submatrix r c).det ≠ 0 → l ≤ M.rank
```

[`PermPaper4Barriers.Band.open_minor`](PermPaper4Barriers/BandLinear.lean#L89)

```lean
PermPaper4Barriers.Band.open_minor :
∀ {K I A B : Type} [inst : Field K] [inst_1 : Fintype A] [Fintype B] (M : Matrix B A (MvPolynomial I K))
  (x : I → K),
  ∃ p,
    (MvPolynomial.eval x) p ≠ 0 ∧
      ∀ (y : I → K),
        (MvPolynomial.eval y) p ≠ 0 →
          (M.map ⇑(MvPolynomial.eval x)).rank ≤ (M.map ⇑(MvPolynomial.eval y)).rank
```

[`PermPaper4Barriers.Band.skeleton`](PermPaper4Barriers/BandLinear.lean#L104)

```lean
PermPaper4Barriers.Band.skeleton :
∀ {K A B : Type} [inst : Field K] [inst_1 : Fintype A] {J : Type} [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] (M : Matrix B A K) (r : J → B) (c : J → A),
  (M.submatrix r c).det ≠ 0 →
    M.rank ≤ Fintype.card J → M = M.submatrix id c * (M.submatrix r c)⁻¹ * M.submatrix r id
```

[`PermPaper4Barriers.Band.matching`](PermPaper4Barriers/BandLinear.lean#L128)

```lean
PermPaper4Barriers.Band.matching :
∀ {K : Type} [inst : Field K] {J : Type} [inst_1 : Fintype J] [inst_2 : DecidableEq J] {M : Matrix J J K},
  M.det ≠ 0 → ∃ π, ∀ (j : J), M (π j) j ≠ 0
```

[`PermPaper4Barriers.Band.double_loss`](PermPaper4Barriers/BandLinear.lean#L139)

```lean
PermPaper4Barriers.Band.double_loss :
∀ {K A B : Type} [inst : Field K] [inst_1 : Fintype A] {T U W : Type} [inst_2 : Fintype T]
  [inst_3 : Fintype U] [inst_4 : Fintype W] (D : Matrix B T K) (L : Matrix T A K) (Z : Matrix T U K)
  (E : Matrix W T K),
  D * Z = 0 →
    E * L = 0 →
      E * Z = 0 →
        Z.rank = Fintype.card U →
          E.rank = Fintype.card W → (D * L).rank + Fintype.card U + Fintype.card W ≤ Fintype.card T
```

</details>

<details>
<summary>PermPaper4Barriers.BandModes · 7 条源码定理 · 19 个内核声明</summary>

[`PermPaper4Barriers.Band.gram`](PermPaper4Barriers/BandModes.lean#L18)

```lean
PermPaper4Barriers.Band.gram :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] (n : ℕ) (k : J → ℕ),
  (PermPaper4Barriers.Band.modes K n k).transpose * PermPaper4Barriers.Band.modes K n k = 2 ^ (n - 1) • 1
```

[`PermPaper4Barriers.Band.modes_rank`](PermPaper4Barriers/BandModes.lean#L31)

```lean
PermPaper4Barriers.Band.modes_rank :
∀ {J : Type} [inst : Fintype J] [inst_1 : DecidableEq J] (K : Type) [inst_2 : Field K] [CharZero K] (n : ℕ)
  (k : J → ℕ), (PermPaper4Barriers.Band.modes K n k).rank = Fintype.card (PermPaper4Barriers.Band.Mode n k)
```

[`PermPaper4Barriers.Band.glue_inv`](PermPaper4Barriers/BandModes.lean#L42)

```lean
PermPaper4Barriers.Band.glue_inv :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] {n : ℕ}
  (M : PermPaper4Barriers.Band.Sign n → Matrix J J K),
  (∀ (s : PermPaper4Barriers.Band.Sign n), (M s).det ≠ 0) →
    (PermPaper4Barriers.Band.glue n M * PermPaper4Barriers.Band.glue n fun s => (M s)⁻¹) = 1
```

[`PermPaper4Barriers.Band.dual_entry`](PermPaper4Barriers/BandModes.lean#L54)

```lean
PermPaper4Barriers.Band.dual_entry :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] {n : ℕ}
  (M : PermPaper4Barriers.Band.Sign n → Matrix J J K) (l : J → ℕ) (q : PermPaper4Barriers.Band.Mode n l)
  (j : J) (s : PermPaper4Barriers.Band.Sign n),
  ((PermPaper4Barriers.Band.modes K n l).transpose * PermPaper4Barriers.Band.glue n M) q (j, s) =
    PermPaper4Barriers.Band.chi K Finset.univ s * (PermPaper4Barriers.Band.chi K (↑q.snd) s * M s q.fst j)
```

[`PermPaper4Barriers.Band.dual_rank`](PermPaper4Barriers/BandModes.lean#L61)

```lean
PermPaper4Barriers.Band.dual_rank :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] {n : ℕ} [CharZero K]
  (M : PermPaper4Barriers.Band.Sign n → Matrix J J K) (l : J → ℕ),
  (∀ (s : PermPaper4Barriers.Band.Sign n), (M s).det ≠ 0) →
    ((PermPaper4Barriers.Band.modes K n l).transpose * PermPaper4Barriers.Band.glue n M).rank =
      Fintype.card (PermPaper4Barriers.Band.Mode n l)
```

[`PermPaper4Barriers.Band.kill`](PermPaper4Barriers/BandModes.lean#L72)

```lean
PermPaper4Barriers.Band.kill :
∀ {K : Type} [inst : Field K] {n : ℕ} {f : PermPaper4Barriers.Band.Sign n → K} {d : ℕ},
  PermPaper4Barriers.Band.Low n d f →
    ∀ (t : Finset (Fin (n - 1))),
      d + t.card + 2 ≤ n →
        ∑ s, PermPaper4Barriers.Band.chi K Finset.univ s * (PermPaper4Barriers.Band.chi K t s * f s) = 0
```

[`PermPaper4Barriers.Band.orthogonal`](PermPaper4Barriers/BandModes.lean#L82)

```lean
PermPaper4Barriers.Band.orthogonal :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] {n : ℕ}
  (M : PermPaper4Barriers.Band.Sign n → Matrix J J K) (k l : J → ℕ),
  (∀ (i j : J),
      (∀ (s : PermPaper4Barriers.Band.Sign n), M s i j = 0) ∨
        k j + l i ≤ n ∧ PermPaper4Barriers.Band.Low n (n - k j - l i) fun s => M s i j) →
    (PermPaper4Barriers.Band.modes K n l).transpose * PermPaper4Barriers.Band.glue n M *
        PermPaper4Barriers.Band.modes K n k =
      0
```

</details>

<details>
<summary>PermPaper4Barriers.BandPhysical · 3 条源码定理 · 13 个内核声明</summary>

[`PermPaper4Barriers.Band.grid_frame`](PermPaper4Barriers/BandPhysical.lean#L21)

```lean
PermPaper4Barriers.Band.grid_frame :
∀ {K : Type} [inst : Field K] {n : ℕ} (s : PermPaper4Barriers.Band.Sign n),
  PermPaper4Barriers.Band.frame n (PermPaper4Barriers.Band.gridParam K n) s =
    PermPaper4Barriers.Band.grid K n s
```

[`PermPaper4Barriers.Band.grid_rank`](PermPaper4Barriers/BandPhysical.lean#L38)

```lean
PermPaper4Barriers.Band.grid_rank :
∀ {K A B : Type} [inst : Field K] {n : ℕ} [inst_1 : Fintype A] [CharZero K]
  (N : PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K] Matrix B A K),
  (PermPaper4Barriers.Band.signed n fun s =>
        N (PermPaper4Barriers.Grad.splitForm (PermPaper4Barriers.Band.grid K n s))).rank =
    (N (PermPaper4Barriers.Grad.target K n)).rank
```

[`PermPaper4Barriers.Band.polarized_band`](PermPaper4Barriers/BandPhysical.lean#L60)

```lean
PermPaper4Barriers.Band.polarized_band :
∀ {K : Type} [inst : Field K] {n a : ℕ} [inst_1 : CharZero K] {S T : Type} [inst_2 : Fintype S]
  [inst_3 : Fintype T] {E : S → Type} {F : T → Type} [inst_4 : (u : S) → Fintype (E u)]
  [(v : T) → Fintype (F v)] (k : S → ℕ) (l : T → ℕ)
  (e : (u : S) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (k u) ≃ₗ[K] E u → K)
  (f : (v : T) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (l v) ≃ₗ[K] F v → K),
  1 ≤ n →
    a ≤ n →
      ∀
        (N :
          PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K]
            Matrix ((v : T) × F v) ((u : S) × E u) K)
        (M :
          Matrix (PermPaper4Barriers.Band.Face n l) (PermPaper4Barriers.Band.Face n k)
            (MvPolynomial (PermPaper4Barriers.Band.Slots n) K)),
        PermPaper4Barriers.Band.Banded n a (fun j => k j.fst) (fun i => l i.fst) M →
          (∀ (w : Fin n × PermPaper4Barriers.Band.Cell n → K),
              N (PermPaper4Barriers.Grad.splitForm w) =
                PermPaper4Barriers.Band.atFrame
                  ((PermPaper4Barriers.Band.endpoint n l f).transpose * M *
                    PermPaper4Barriers.Band.endpoint n k e)
                  w) →
            ∃ z,
              (N (PermPaper4Barriers.Grad.target K n)).rank ≤
                PermPaper4Barriers.Band.U n a * (N (PermPaper4Barriers.Grad.splitForm z)).rank
```

</details>

<details>
<summary>PermPaper4Barriers.BandPolar · 4 条源码定理 · 15 个内核声明</summary>

[`PermPaper4Barriers.Band.read_power`](PermPaper4Barriers/BandPolar.lean#L14)

```lean
PermPaper4Barriers.Band.read_power :
∀ {K I : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype I] {n d : ℕ} (w : Fin n × I → K)
  (L : Module.Dual K (PermPaper4Barriers.Grad.Forms I K d)),
  ∃ P,
    P.IsHomogeneous d ∧
      (∀ (t : Fin n → K),
          (MvPolynomial.eval t) P =
            L (PermPaper4Barriers.Band.powerForm d (PermPaper4Barriers.Band.blend w t))) ∧
        ∀ (s : PermPaper4Barriers.Band.Slice n d),
          P.coeff (PermPaper4Barriers.Band.sqIdx ↑s) =
            ↑d.factorial * L (PermPaper4Barriers.Band.faceProduct s w)
```

[`PermPaper4Barriers.Band.coupling_degree`](PermPaper4Barriers/BandPolar.lean#L52)

```lean
PermPaper4Barriers.Band.coupling_degree :
∀ {K I : Type} [inst : Field K] [inst_1 : CharZero K] {n k l : ℕ} (H : MvPolynomial I K)
  (h : H.IsHomogeneous (n - k - l)) (s : PermPaper4Barriers.Band.Slice n k)
  (t : PermPaper4Barriers.Band.Slice n l), (PermPaper4Barriers.Band.coupling H h s t).totalDegree ≤ n - k - l
```

[`PermPaper4Barriers.Band.coupling_zero`](PermPaper4Barriers/BandPolar.lean#L60)

```lean
PermPaper4Barriers.Band.coupling_zero :
∀ {K I : Type} [inst : Field K] [inst_1 : CharZero K] {n k l : ℕ}
  (h : MvPolynomial.IsHomogeneous 0 (n - k - l)) (s : PermPaper4Barriers.Band.Slice n k)
  (t : PermPaper4Barriers.Band.Slice n l), PermPaper4Barriers.Band.coupling 0 h s t = 0
```

[`PermPaper4Barriers.Band.polarize`](PermPaper4Barriers/BandPolar.lean#L72)

```lean
PermPaper4Barriers.Band.polarize :
∀ {K I : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype I] {n k l : ℕ}
  (N : Module.Dual K (PermPaper4Barriers.Grad.Forms I K n))
  (L : Module.Dual K (PermPaper4Barriers.Grad.Forms I K k))
  (R : Module.Dual K (PermPaper4Barriers.Grad.Forms I K l)) (H : MvPolynomial I K)
  (h : H.IsHomogeneous (n - k - l)),
  (∀ (v : I → K),
      N (PermPaper4Barriers.Band.powerForm n v) =
        L (PermPaper4Barriers.Band.powerForm k v) * R (PermPaper4Barriers.Band.powerForm l v) *
          (MvPolynomial.eval v) H) →
    ∀ (w : Fin n × I → K),
      N (PermPaper4Barriers.Grad.splitForm w) =
        ∑ s,
          ∑ t,
            L (PermPaper4Barriers.Band.faceProduct s w) * R (PermPaper4Barriers.Band.faceProduct t w) *
              (MvPolynomial.eval w) (PermPaper4Barriers.Band.coupling H h s t)
```

</details>

<details>
<summary>PermPaper4Barriers.BandRank · 4 条源码定理 · 8 个内核声明</summary>

[`PermPaper4Barriers.Band.col_degree`](PermPaper4Barriers/BandRank.lean#L20)

```lean
PermPaper4Barriers.Band.col_degree :
∀ {K B I J D : Type} [inst : Field K] {n a : ℕ} [inst_1 : Fintype J] (Y : Matrix B J (MvPolynomial I K))
  (M : Matrix J D (MvPolynomial I K)) {k : D → ℕ} {l : J → ℕ},
  (∀ (b : B) (i : J), (Y b i).totalDegree ≤ l i) →
    PermPaper4Barriers.Band.Banded n a k l M → ∀ (b : B) (j : D), ((Y * M) b j).totalDegree ≤ n - k j
```

[`PermPaper4Barriers.Band.row_degree`](PermPaper4Barriers/BandRank.lean#L32)

```lean
PermPaper4Barriers.Band.row_degree :
∀ {K A I J D : Type} [inst : Field K] {n a : ℕ} [inst_1 : Fintype D] (M : Matrix J D (MvPolynomial I K))
  (W : Matrix D A (MvPolynomial I K)) {k : D → ℕ} {l : J → ℕ},
  (∀ (j : D) (b : A), (W j b).totalDegree ≤ k j) →
    PermPaper4Barriers.Band.Banded n a k l M → ∀ (i : J) (b : A), ((M * W) i b).totalDegree ≤ n - l i
```

[`PermPaper4Barriers.Band.compression`](PermPaper4Barriers/BandRank.lean#L46)

```lean
PermPaper4Barriers.Band.compression :
∀ {K A B I J D : Type} [inst : Field K] [inst_1 : Fintype A] [Fintype B] [inst_3 : Fintype J]
  [inst_4 : Fintype D] (Y : Matrix B J (MvPolynomial I K)) (M : Matrix J D (MvPolynomial I K))
  (W : Matrix D A (MvPolynomial I K)) [CharZero K],
  (∃ y, (PermPaper4Barriers.Band.atFrame Y y).rank = Fintype.card J) →
    (∃ w, (PermPaper4Barriers.Band.atFrame W w).rank = Fintype.card D) →
      ∀ (v : I → K),
        ∃ z, (PermPaper4Barriers.Band.atFrame M v).rank ≤ (PermPaper4Barriers.Band.atFrame (Y * M * W) z).rank
```

[`PermPaper4Barriers.Band.bandwidth`](PermPaper4Barriers/BandRank.lean#L66)

```lean
PermPaper4Barriers.Band.bandwidth :
∀ {K A B I J D : Type} [inst : Field K] {n a : ℕ} [inst_1 : Fintype A] [Fintype B] [inst_3 : Fintype J]
  [inst_4 : Fintype D] (Y : Matrix B J (MvPolynomial I K)) (M : Matrix J D (MvPolynomial I K))
  (W : Matrix D A (MvPolynomial I K)) [CharZero K],
  1 ≤ n →
    a ≤ n →
      ∀ (k : D → ℕ) (l : J → ℕ),
        (∀ (j : D), k j ≤ n) →
          (∀ (i : J), l i ≤ n) →
            (∀ (b : B) (i : J), (Y b i).totalDegree ≤ l i) →
              (∀ (j : D) (b : A), (W j b).totalDegree ≤ k j) →
                PermPaper4Barriers.Band.Banded n a k l M →
                  (∃ y, (PermPaper4Barriers.Band.atFrame Y y).rank = Fintype.card J) →
                    (∃ w, (PermPaper4Barriers.Band.atFrame W w).rank = Fintype.card D) →
                      ∀ (p : PermPaper4Barriers.Band.Param n I → K),
                        ∃ z,
                          (PermPaper4Barriers.Band.signed n fun s =>
                                PermPaper4Barriers.Band.atFrame (Y * M * W)
                                  (PermPaper4Barriers.Band.frame n p s)).rank ≤
                            PermPaper4Barriers.Band.U n a *
                              (PermPaper4Barriers.Band.atFrame (Y * M * W) z).rank
```

</details>

<details>
<summary>PermPaper4Barriers.BandTheorem · 9 条源码定理 · 31 个内核声明</summary>

[`PermPaper4Barriers.Band.rank_bdd`](PermPaper4Barriers/BandTheorem.lean#L16)

```lean
PermPaper4Barriers.Band.rank_bdd :
∀ {K A B : Type} [inst : Field K] {n : ℕ} [inst_1 : Fintype A]
  (N : PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K] Matrix B A K),
  BddAbove (Set.range fun z => (N (PermPaper4Barriers.Grad.splitForm z)).rank)
```

[`PermPaper4Barriers.Band.attained`](PermPaper4Barriers/BandTheorem.lean#L22)

```lean
PermPaper4Barriers.Band.attained :
∀ {K A B : Type} [inst : Field K] {n : ℕ} [inst_1 : Fintype A]
  (N : PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K] Matrix B A K),
  ∃ z, (N (PermPaper4Barriers.Grad.splitForm z)).rank = PermPaper4Barriers.Band.splitRank N
```

[`PermPaper4Barriers.Band.products_zero`](PermPaper4Barriers/BandTheorem.lean#L32)

```lean
PermPaper4Barriers.Band.products_zero :
∀ {K : Type} [inst : Field K] {n : ℕ} {R : Type} [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (V : Submodule K R) (L : R →ₗ[K] K),
  (∀ (f : Fin n → R), (∀ (i : Fin n), f i ∈ V) → L (∏ i, f i) = 0) → ∀ p ∈ V ^ n, L p = 0
```

[`PermPaper4Barriers.Band.splitRank_pos`](PermPaper4Barriers/BandTheorem.lean#L57)

```lean
PermPaper4Barriers.Band.splitRank_pos :
∀ {K A B : Type} [inst : Field K] {n : ℕ} [inst_1 : Fintype A] [Fintype B]
  (N : PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K] Matrix B A K),
  N ≠ 0 → 0 < PermPaper4Barriers.Band.splitRank N
```

[`PermPaper4Barriers.Band.compressed_band`](PermPaper4Barriers/BandTheorem.lean#L113)

```lean
PermPaper4Barriers.Band.compressed_band :
∀ {K : Type} [inst : Field K] {n a : ℕ} {S T : Type} {E : S → Type} {F : T → Type} (k : S → ℕ) (l : T → ℕ)
  (e : (u : S) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (k u) ≃ₗ[K] E u → K)
  (f : (v : T) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (l v) ≃ₗ[K] F v → K)
  (N :
    PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K]
      Matrix ((v : T) × F v) ((u : S) × E u) K)
  (H : T → S → MvPolynomial (PermPaper4Barriers.Band.Cell n) K) [inst_1 : CharZero K]
  (h : PermPaper4Barriers.Band.Symbol k l e f N H a),
  PermPaper4Barriers.Band.Banded n a (fun j => k j.fst) (fun i => l i.fst)
    (PermPaper4Barriers.Band.compressed k l e f N H h)
```

[`PermPaper4Barriers.Band.polarized_action`](PermPaper4Barriers/BandTheorem.lean#L128)

```lean
PermPaper4Barriers.Band.polarized_action :
∀ {K : Type} [inst : Field K] {n a : ℕ} {S T : Type} {E : S → Type} {F : T → Type} (k : S → ℕ) (l : T → ℕ)
  (e : (u : S) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (k u) ≃ₗ[K] E u → K)
  (f : (v : T) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (l v) ≃ₗ[K] F v → K)
  (N :
    PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K]
      Matrix ((v : T) × F v) ((u : S) × E u) K)
  (H : T → S → MvPolynomial (PermPaper4Barriers.Band.Cell n) K) [inst_1 : CharZero K]
  (h : PermPaper4Barriers.Band.Symbol k l e f N H a) [inst_2 : Fintype S] [inst_3 : Fintype T]
  (w : PermPaper4Barriers.Band.Slots n → K),
  N (PermPaper4Barriers.Grad.splitForm w) =
    PermPaper4Barriers.Band.atFrame
      ((PermPaper4Barriers.Band.endpoint n l f).transpose * PermPaper4Barriers.Band.compressed k l e f N H h *
        PermPaper4Barriers.Band.endpoint n k e)
      w
```

[`PermPaper4Barriers.Band.free_endpoint`](PermPaper4Barriers/BandTheorem.lean#L160)

```lean
PermPaper4Barriers.Band.free_endpoint :
∀ {K : Type} [inst : Field K] {n a : ℕ} {S T : Type} {E : S → Type} {F : T → Type} (k : S → ℕ) (l : T → ℕ)
  (e : (u : S) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (k u) ≃ₗ[K] E u → K)
  (f : (v : T) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (l v) ≃ₗ[K] F v → K)
  (N :
    PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K]
      Matrix ((v : T) × F v) ((u : S) × E u) K)
  (H : T → S → MvPolynomial (PermPaper4Barriers.Band.Cell n) K) [CharZero K],
  PermPaper4Barriers.Band.Symbol k l e f N H a →
    ∀ [inst_2 : Fintype S] [Fintype T] [inst_4 : (u : S) → Fintype (E u)] [(v : T) → Fintype (F v)],
      2 ≤ n →
        a ≤ n →
          (N (PermPaper4Barriers.Grad.target K n)).rank ≤
            PermPaper4Barriers.Band.U n a * PermPaper4Barriers.Band.splitRank N
```

[`PermPaper4Barriers.Band.free_endpoint_strict`](PermPaper4Barriers/BandTheorem.lean#L167)

```lean
PermPaper4Barriers.Band.free_endpoint_strict :
∀ {K : Type} [inst : Field K] {n a : ℕ} {S T : Type} {E : S → Type} {F : T → Type} (k : S → ℕ) (l : T → ℕ)
  (e : (u : S) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (k u) ≃ₗ[K] E u → K)
  (f : (v : T) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (l v) ≃ₗ[K] F v → K)
  (N :
    PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K]
      Matrix ((v : T) × F v) ((u : S) × E u) K)
  (H : T → S → MvPolynomial (PermPaper4Barriers.Band.Cell n) K) [CharZero K],
  PermPaper4Barriers.Band.Symbol k l e f N H a →
    ∀ [inst_2 : Fintype S] [Fintype T] [inst_4 : (u : S) → Fintype (E u)] [(v : T) → Fintype (F v)],
      a + 3 ≤ n →
        (N (PermPaper4Barriers.Grad.target K n)).rank ≤
          (2 ^ (n - 1) - 1) * PermPaper4Barriers.Band.splitRank N
```

[`PermPaper4Barriers.Band.rank_quotient`](PermPaper4Barriers/BandTheorem.lean#L173)

```lean
PermPaper4Barriers.Band.rank_quotient :
∀ {K : Type} [inst : Field K] {n a : ℕ} {S T : Type} {E : S → Type} {F : T → Type} (k : S → ℕ) (l : T → ℕ)
  (e : (u : S) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (k u) ≃ₗ[K] E u → K)
  (f : (v : T) → PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K (l v) ≃ₗ[K] F v → K)
  (N :
    PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K]
      Matrix ((v : T) × F v) ((u : S) × E u) K)
  (H : T → S → MvPolynomial (PermPaper4Barriers.Band.Cell n) K) [CharZero K],
  PermPaper4Barriers.Band.Symbol k l e f N H a →
    ∀ [inst_2 : Fintype S] [Fintype T] [inst_4 : (u : S) → Fintype (E u)] [(v : T) → Fintype (F v)],
      2 ≤ n → a ≤ n → N ≠ 0 → PermPaper4Barriers.Band.quotient N ≤ ↑(PermPaper4Barriers.Band.U n a)
```

</details>

<details>
<summary>PermPaper4Barriers.BandWindow · 9 条源码定理 · 45 个内核声明</summary>

[`PermPaper4Barriers.Band.split_window`](PermPaper4Barriers/BandWindow.lean#L24)

```lean
PermPaper4Barriers.Band.split_window :
∀ {n a k : ℕ},
  1 ≤ n →
    k + a ≤ n →
      PermPaper4Barriers.Band.window n a k + PermPaper4Barriers.Band.loss n k +
          PermPaper4Barriers.Band.loss n (n - k - a) =
        2 ^ (n - 1)
```

[`PermPaper4Barriers.Band.loss_mono`](PermPaper4Barriers/BandWindow.lean#L36)

```lean
PermPaper4Barriers.Band.loss_mono :
∀ {k l : ℕ} (n : ℕ), k ≤ l → PermPaper4Barriers.Band.loss n k ≤ PermPaper4Barriers.Band.loss n l
```

[`PermPaper4Barriers.Band.loss_pos`](PermPaper4Barriers/BandWindow.lean#L41)

```lean
PermPaper4Barriers.Band.loss_pos :
∀ {n k : ℕ}, 1 ≤ n → 2 ≤ k → 1 ≤ PermPaper4Barriers.Band.loss n k
```

[`PermPaper4Barriers.Band.matched`](PermPaper4Barriers/BandWindow.lean#L47)

```lean
PermPaper4Barriers.Band.matched :
∀ {n a k l : ℕ},
  1 ≤ n →
    a ≤ n →
      n ≤ k + l + a →
        2 ^ (n - 1) ≤
          PermPaper4Barriers.Band.U n a + PermPaper4Barriers.Band.loss n k + PermPaper4Barriers.Band.loss n l
```

[`PermPaper4Barriers.Band.strict`](PermPaper4Barriers/BandWindow.lean#L55)

```lean
PermPaper4Barriers.Band.strict :
∀ {n a : ℕ}, a + 3 ≤ n → PermPaper4Barriers.Band.U n a ≤ 2 ^ (n - 1) - 1
```

[`PermPaper4Barriers.Band.peak`](PermPaper4Barriers/BandWindow.lean#L66)

```lean
PermPaper4Barriers.Band.peak :
∀ (n a : ℕ), PermPaper4Barriers.Band.U n a ≤ (a + 2) * (n - 1).choose ((n - 1) / 2)
```

[`PermPaper4Barriers.Band.eleven`](PermPaper4Barriers/BandWindow.lean#L81)

```lean
PermPaper4Barriers.Band.eleven :
PermPaper4Barriers.Band.U 11 1 = 672 ∧
  PermPaper4Barriers.Band.U 11 2 = 792 ∧ PermPaper4Barriers.Band.U 11 3 = 912
```

[`PermPaper4Barriers.Band.single`](PermPaper4Barriers/BandWindow.lean#L83)

```lean
PermPaper4Barriers.Band.single :
∀ {n a k : ℕ},
  1 ≤ n →
    k + k + a = n → PermPaper4Barriers.Band.window n a k + 2 * PermPaper4Barriers.Band.loss n k = 2 ^ (n - 1)
```

[`PermPaper4Barriers.Band.sqrt_cut`](PermPaper4Barriers/BandWindow.lean#L90)

```lean
PermPaper4Barriers.Band.sqrt_cut :
∀ {n : ℕ}, 12 ≤ n → 2 ≤ n / 2 - ((n - 1).sqrt + 1)
```

</details>


### 定理 4　维数乘积、盒数预算与条件秩推导

<details>
<summary>PermPaper4Barriers.Young · 60 条源码定理 · 165 个内核声明</summary>

[`PermPaper4Barriers.Young.length_le`](PermPaper4Barriers/Young.lean#L27)

```lean
PermPaper4Barriers.Young.length_le :
∀ (b : YoungDiagram), PermPaper4Barriers.Young.length b ≤ PermPaper4Barriers.Young.boxes b
```

[`PermPaper4Barriers.Young.box_row_lt`](PermPaper4Barriers/Young.lean#L32)

```lean
PermPaper4Barriers.Young.box_row_lt :
∀ {b : YoungDiagram} {c : ℕ × ℕ}, c ∈ b.cells → c.1 < PermPaper4Barriers.Young.length b
```

[`PermPaper4Barriers.Young.row_sum`](PermPaper4Barriers/Young.lean#L36)

```lean
PermPaper4Barriers.Young.row_sum :
∀ (b : YoungDiagram),
  ∑ i ∈ Finset.range (PermPaper4Barriers.Young.length b), ↑(b.rowLen i) = ↑(PermPaper4Barriers.Young.boxes b)
```

[`PermPaper4Barriers.Young.floorContent_pos`](PermPaper4Barriers/Young.lean#L71)

```lean
PermPaper4Barriers.Young.floorContent_pos :
∀ {u h : ℕ}, h ≤ u → 0 < PermPaper4Barriers.Young.floorContent u h
```

[`PermPaper4Barriers.Young.correction_pos`](PermPaper4Barriers/Young.lean#L75)

```lean
PermPaper4Barriers.Young.correction_pos :
∀ {u h : ℕ},
  h ≤ u → ↑h < 2 * PermPaper4Barriers.Young.floorContent u h → 0 < PermPaper4Barriers.Young.correction u h
```

[`PermPaper4Barriers.Young.content_lb`](PermPaper4Barriers/Young.lean#L82)

```lean
PermPaper4Barriers.Young.content_lb :
∀ {b : YoungDiagram} {c : ℕ × ℕ} {u h : ℕ},
  PermPaper4Barriers.Young.boxes b ≤ h →
    c ∈ b.cells → PermPaper4Barriers.Young.floorContent u h ≤ ↑u + ↑c.2 - ↑c.1
```

[`PermPaper4Barriers.Young.schur_pos`](PermPaper4Barriers/Young.lean#L88)

```lean
PermPaper4Barriers.Young.schur_pos :
∀ {u : ℕ} {b : YoungDiagram}, PermPaper4Barriers.Young.boxes b ≤ u → 0 < PermPaper4Barriers.Young.schur u b
```

[`PermPaper4Barriers.Young.schur_growth`](PermPaper4Barriers/Young.lean#L94)

```lean
PermPaper4Barriers.Young.schur_growth :
∀ {u h : ℕ} (n : ℕ) {b : YoungDiagram},
  PermPaper4Barriers.Young.boxes b ≤ h →
    h ≤ u →
      PermPaper4Barriers.Young.schur (u + n) b ≤
        (1 + ↑n / PermPaper4Barriers.Young.floorContent u h) ^ PermPaper4Barriers.Young.boxes b *
          PermPaper4Barriers.Young.schur u b
```

[`PermPaper4Barriers.Young.gap_lb`](PermPaper4Barriers/Young.lean#L113)

```lean
PermPaper4Barriers.Young.gap_lb :
∀ {u h : ℕ} {b d : YoungDiagram} {c : ℕ × ℕ},
  PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
    c ∈ PermPaper4Barriers.Young.rows b d →
      PermPaper4Barriers.Young.floorContent u h ≤ PermPaper4Barriers.Young.gap u c
```

[`PermPaper4Barriers.Young.defect_bounds`](PermPaper4Barriers/Young.lean#L123)

```lean
PermPaper4Barriers.Young.defect_bounds :
∀ {u h : ℕ} {b d : YoungDiagram} {c : ℕ × ℕ},
  PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
    h ≤ u →
      c ∈ PermPaper4Barriers.Young.rows b d →
        0 ≤ PermPaper4Barriers.Young.defect u b d c ∧
          PermPaper4Barriers.Young.defect u b d c < 1 ∧
            PermPaper4Barriers.Young.defect u b d c ≤
              ↑(b.rowLen c.1) * ↑(d.rowLen c.2) / PermPaper4Barriers.Young.floorContent u h ^ 2
```

[`PermPaper4Barriers.Young.prod_estimate`](PermPaper4Barriers/Young.lean#L140)

```lean
PermPaper4Barriers.Young.prod_estimate :
∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℝ),
  (∀ i ∈ s, 0 ≤ f i ∧ f i < 1) → 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)
```

[`PermPaper4Barriers.Young.mixed_bounds`](PermPaper4Barriers/Young.lean#L154)

```lean
PermPaper4Barriers.Young.mixed_bounds :
∀ {u h : ℕ} {b d : YoungDiagram},
  PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
    h ≤ u →
      PermPaper4Barriers.Young.correction u h ≤ PermPaper4Barriers.Young.mixed u b d ∧
        PermPaper4Barriers.Young.mixed u b d ≤ 1
```

[`PermPaper4Barriers.Young.D_pos`](PermPaper4Barriers/Young.lean#L178)

```lean
PermPaper4Barriers.Young.D_pos :
∀ {u : ℕ} {b d : YoungDiagram},
  PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ u →
    0 < PermPaper4Barriers.Young.D u b d
```

[`PermPaper4Barriers.Young.D_growth`](PermPaper4Barriers/Young.lean#L184)

```lean
PermPaper4Barriers.Young.D_growth :
∀ {u h : ℕ} (n : ℕ) {b d : YoungDiagram},
  PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
    h ≤ u →
      ↑h < 2 * PermPaper4Barriers.Young.floorContent u h →
        PermPaper4Barriers.Young.D (u + n) b d ≤
          PermPaper4Barriers.Young.ceiling u n h * PermPaper4Barriers.Young.D u b d
```

[`PermPaper4Barriers.Young.weyl_ratio`](PermPaper4Barriers/Young.lean#L217)

```lean
PermPaper4Barriers.Young.weyl_ratio :
∀ {u h : ℕ} (n : ℕ) {b d : YoungDiagram},
  PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
    h ≤ u →
      ↑h < 2 * PermPaper4Barriers.Young.floorContent u h →
        PermPaper4Barriers.Young.D (u + n) b d / PermPaper4Barriers.Young.D u b d ≤
          (1 + ↑n / PermPaper4Barriers.Young.floorContent u h) ^ h /
            (1 - ↑h ^ 2 / (4 * PermPaper4Barriers.Young.floorContent u h ^ 2))
```

[`PermPaper4Barriers.Young.slots_add`](PermPaper4Barriers/Young.lean#L228)

```lean
PermPaper4Barriers.Young.slots_add :
∀ (n : ℕ), PermPaper4Barriers.Young.slots n + n = n ^ 2
```

[`PermPaper4Barriers.Young.quadratic_content`](PermPaper4Barriers/Young.lean#L232)

```lean
PermPaper4Barriers.Young.quadratic_content :
∀ {h n : ℕ},
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      h ≤ PermPaper4Barriers.Young.slots n ∧
        99 / 100 * ↑n ^ 2 < PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h ∧
          ↑h < PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h
```

[`PermPaper4Barriers.Young.length_gate`](PermPaper4Barriers/Young.lean#L244)

```lean
PermPaper4Barriers.Young.length_gate :
∀ {h n : ℕ} {b d : YoungDiagram},
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
        PermPaper4Barriers.Young.length b + PermPaper4Barriers.Young.length d ≤
          PermPaper4Barriers.Young.slots n
```

[`PermPaper4Barriers.Young.quadratic_ceiling`](PermPaper4Barriers/Young.lean#L249)

```lean
PermPaper4Barriers.Young.quadratic_ceiling :
∀ {h n : ℕ},
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      PermPaper4Barriers.Young.ceiling (PermPaper4Barriers.Young.slots n) n h ≤
        PermPaper4Barriers.Young.growth n
```

[`PermPaper4Barriers.Young.quadratic_ratio`](PermPaper4Barriers/Young.lean#L279)

```lean
PermPaper4Barriers.Young.quadratic_ratio :
∀ {h n : ℕ} {b d : YoungDiagram},
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
        PermPaper4Barriers.Young.D (n ^ 2) b d /
            PermPaper4Barriers.Young.D (PermPaper4Barriers.Young.slots n) b d ≤
          2 ^ (1 + ↑n / 512)
```

[`PermPaper4Barriers.Young.term_nonneg`](PermPaper4Barriers/Young.lean#L306)

```lean
PermPaper4Barriers.Young.term_nonneg :
∀ {n u : ℕ} {p : PermPaper4Barriers.Young.Group},
  PermPaper4Barriers.Young.boxes p.b + PermPaper4Barriers.Young.boxes p.d ≤ u →
    0 ≤ PermPaper4Barriers.Young.term n u p
```

[`PermPaper4Barriers.Young.term_growth`](PermPaper4Barriers/Young.lean#L312)

```lean
PermPaper4Barriers.Young.term_growth :
∀ {n h : ℕ} {p : PermPaper4Barriers.Young.Group},
  PermPaper4Barriers.Young.boxes p.b + PermPaper4Barriers.Young.boxes p.d ≤ h →
    h ≤ PermPaper4Barriers.Young.slots n →
      ↑h < 2 * PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h →
        PermPaper4Barriers.Young.term n (n ^ 2) p ≤
          PermPaper4Barriers.Young.ceiling (PermPaper4Barriers.Young.slots n) n h *
            PermPaper4Barriers.Young.term n (PermPaper4Barriers.Young.slots n) p
```

[`PermPaper4Barriers.Young.singleSum_growth`](PermPaper4Barriers/Young.lean#L323)

```lean
PermPaper4Barriers.Young.singleSum_growth :
∀ {ι : Type u_1} {s : Finset ι} {p : ι → PermPaper4Barriers.Young.Group} {n h : ℕ},
  PermPaper4Barriers.Young.budget s p h →
    h ≤ PermPaper4Barriers.Young.slots n →
      ↑h < 2 * PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h →
        PermPaper4Barriers.Young.singleSum n (n ^ 2) s p ≤
          PermPaper4Barriers.Young.ceiling (PermPaper4Barriers.Young.slots n) n h *
            PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p
```

[`PermPaper4Barriers.Young.permSum_growth`](PermPaper4Barriers/Young.lean#L330)

```lean
PermPaper4Barriers.Young.permSum_growth :
∀ {ι : Type u_1} {s : Finset ι} {p : ι → PermPaper4Barriers.Young.Group} {n h : ℕ},
  PermPaper4Barriers.Young.budget s p h →
    h ≤ PermPaper4Barriers.Young.slots n →
      ↑h < 2 * PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h →
        PermPaper4Barriers.Young.permSum n s p ≤
          ↑(n.choose (n / 2)) * PermPaper4Barriers.Young.ceiling (PermPaper4Barriers.Young.slots n) n h *
            PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p
```

[`PermPaper4Barriers.Young.grouped_weyl_ratio`](PermPaper4Barriers/Young.lean#L346)

```lean
PermPaper4Barriers.Young.grouped_weyl_ratio :
∀ {ι : Type u_1} {s : Finset ι} {p : ι → PermPaper4Barriers.Young.Group} {n h : ℕ} {r d : ℝ},
  PermPaper4Barriers.Young.budget s p h →
    h ≤ PermPaper4Barriers.Young.slots n →
      ↑h < 2 * PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h →
        0 < r →
          PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p ≤ r →
            d ≤ PermPaper4Barriers.Young.permSum n s p →
              d / r ≤
                ↑(n.choose (n / 2)) * PermPaper4Barriers.Young.ceiling (PermPaper4Barriers.Young.slots n) n h
```

[`PermPaper4Barriers.Young.quadratic_sums`](PermPaper4Barriers/Young.lean#L357)

```lean
PermPaper4Barriers.Young.quadratic_sums :
∀ {ι : Type u_1} {s : Finset ι} {p : ι → PermPaper4Barriers.Young.Group} {n h : ℕ},
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      PermPaper4Barriers.Young.budget s p h →
        PermPaper4Barriers.Young.singleSum n (n ^ 2) s p ≤
          PermPaper4Barriers.Young.growth n *
            PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p
```

[`PermPaper4Barriers.Young.schur_restriction`](PermPaper4Barriers/Young.lean#L367)

```lean
PermPaper4Barriers.Young.schur_restriction :
∀ {n u t : ℕ} {b : YoungDiagram},
  PermPaper4Barriers.Young.boxes b = t →
    t ≤ n →
      t < u →
        PermPaper4Barriers.Young.schur n b / PermPaper4Barriers.Young.schur u b ≤ ((↑n + ↑t) / (↑u - ↑t)) ^ t
```

[`PermPaper4Barriers.Young.choose_bound`](PermPaper4Barriers/Young.lean#L399)

```lean
PermPaper4Barriers.Young.choose_bound :
∀ {m t : ℕ}, ↑(m.choose t) ≤ (3 / ↑t * ↑m) ^ t
```

[`PermPaper4Barriers.Young.cut_bounds`](PermPaper4Barriers/Young.lean#L411)

```lean
PermPaper4Barriers.Young.cut_bounds :
∀ {n : ℕ},
  128 ≤ n →
    21 ≤ PermPaper4Barriers.Young.cut n ∧
      6 * PermPaper4Barriers.Young.cut n ≤ n ∧ n ≤ 7 * PermPaper4Barriers.Young.cut n
```

[`PermPaper4Barriers.Young.concentration_ratio`](PermPaper4Barriers/Young.lean#L416)

```lean
PermPaper4Barriers.Young.concentration_ratio :
∀ {n u : ℕ},
  128 ≤ n →
    PermPaper4Barriers.Young.slots n ≤ u →
      (↑n + ↑(PermPaper4Barriers.Young.cut n)) / (↑u - ↑(PermPaper4Barriers.Young.cut n)) ≤ 6 / (5 * ↑n)
```

[`PermPaper4Barriers.Young.tail_bound`](PermPaper4Barriers/Young.lean#L427)

```lean
PermPaper4Barriers.Young.tail_bound :
∀ {n u m : ℕ},
  128 ≤ n →
    PermPaper4Barriers.Young.slots n ≤ u →
      m ≤ n ^ 2 / 1024 →
        ↑(m.choose (PermPaper4Barriers.Young.cut n)) *
            ((↑n + ↑(PermPaper4Barriers.Young.cut n)) / (↑u - ↑(PermPaper4Barriers.Young.cut n))) ^
              PermPaper4Barriers.Young.cut n ≤
          (1 / 40) ^ PermPaper4Barriers.Young.cut n
```

[`PermPaper4Barriers.Young.concentration_per_shape`](PermPaper4Barriers/Young.lean#L454)

```lean
PermPaper4Barriers.Young.concentration_per_shape :
∀ {n u m : ℕ} {b : YoungDiagram},
  128 ≤ n →
    PermPaper4Barriers.Young.slots n ≤ u →
      m ≤ n ^ 2 / 1024 →
        PermPaper4Barriers.Young.boxes b = PermPaper4Barriers.Young.cut n →
          ↑(m.choose (PermPaper4Barriers.Young.cut n)) *
              (PermPaper4Barriers.Young.schur n b / PermPaper4Barriers.Young.schur u b) ≤
            (1 / 40) ^ PermPaper4Barriers.Young.cut n
```

[`PermPaper4Barriers.Young.specializations`](PermPaper4Barriers/Young.lean#L464)

```lean
PermPaper4Barriers.Young.specializations :
∀ {n : ℕ},
  128 ≤ n →
    ↑((n + PermPaper4Barriers.Young.cut n - 2).choose (PermPaper4Barriers.Young.cut n)) ≤
      24 ^ PermPaper4Barriers.Young.cut n
```

[`PermPaper4Barriers.Young.restrict_loss`](PermPaper4Barriers/Young.lean#L484)

```lean
PermPaper4Barriers.Young.restrict_loss :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup F] [inst_4 : _root_.Module K F] [FiniteDimensional K E]
  (W : Submodule K E) (f : E →ₗ[K] F),
  Module.finrank K ↥W ≤ Module.finrank K ↥(W ⊓ f.ker) + Module.finrank K ↥f.range
```

[`PermPaper4Barriers.Young.finite_loss`](PermPaper4Barriers/Young.lean#L491)

```lean
PermPaper4Barriers.Young.finite_loss :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup F] [inst_4 : _root_.Module K F] [FiniteDimensional K E]
  {Y : Type u_4} (A : Y → E →ₗ[K] F) (s : Finset Y) {r : ℝ},
  (∀ (y : Y), ↑(Module.finrank K ↥(A y).range) ≤ r) →
    ↑(Module.finrank K E) ≤ ↑(Module.finrank K ↥(⨅ y ∈ s, (A y).ker)) + ↑s.card * r
```

[`PermPaper4Barriers.Young.specialization_loss`](PermPaper4Barriers/Young.lean#L511)

```lean
PermPaper4Barriers.Young.specialization_loss :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup F] [inst_4 : _root_.Module K F] [FiniteDimensional K E]
  [FiniteDimensional K F] {Y : Type u_4} {I : Type u_5} [inst_7 : Fintype I] (A : Y → E →ₗ[K] F)
  (C : I → E →ₗ[K] F) {r : ℝ},
  0 ≤ r →
    (∀ (y : Y), A y ∈ Submodule.span K (Set.range C)) →
      (∀ (y : Y), ↑(Module.finrank K ↥(A y).range) ≤ r) →
        ↑(Module.finrank K E) ≤
          ↑(Module.finrank K ↥(PermPaper4Barriers.Young.common A)) + ↑(Fintype.card I) * r
```

[`PermPaper4Barriers.Young.shear_loss`](PermPaper4Barriers/Young.lean#L545)

```lean
PermPaper4Barriers.Young.shear_loss :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup F] [inst_4 : _root_.Module K F] [FiniteDimensional K E]
  [FiniteDimensional K F] {n : ℕ},
  128 ≤ n →
    ∀ (C : Sym (Fin (n - 1)) (PermPaper4Barriers.Young.cut n) → E →ₗ[K] F),
      (∀ (y : Fin (n - 1) → K),
          ↑(Module.finrank K ↥(PermPaper4Barriers.Young.family C y).range) ≤
            2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n * ↑(Module.finrank K E)) →
        3 / 4 * ↑(Module.finrank K E) ≤
          ↑(Module.finrank K ↥(PermPaper4Barriers.Young.common (PermPaper4Barriers.Young.family C)))
```

[`PermPaper4Barriers.Young.cut_characters`](PermPaper4Barriers/Young.lean#L573)

```lean
PermPaper4Barriers.Young.cut_characters :
∀ {n : ℕ},
  128 ≤ n →
    2 ^ (PermPaper4Barriers.Young.cut n - 1) ≤
      Fintype.card (PermPaper4Barriers.Band.Short n (PermPaper4Barriers.Young.cut n + 1))
```

[`PermPaper4Barriers.Young.extract`](PermPaper4Barriers/Young.lean#L600)

```lean
PermPaper4Barriers.Young.extract :
∀ {n : ℕ} {K : Type} [inst : Field K] {E : Type u_1} {V : Type u_2} [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module K V] (f : V →ₗ[K] E)
  (x : PermPaper4Barriers.Band.Short n (PermPaper4Barriers.Young.cut n + 1) → V)
  (t : PermPaper4Barriers.Band.Short n (PermPaper4Barriers.Young.cut n + 1)),
  ∑ s, PermPaper4Barriers.Band.chi K (↑t) s • (PermPaper4Barriers.Young.packet f n) x s =
    2 ^ (n - 1) • f (x t)
```

[`PermPaper4Barriers.Young.packet_inj`](PermPaper4Barriers/Young.lean#L612)

```lean
PermPaper4Barriers.Young.packet_inj :
∀ {K : Type} [inst : Field K] {E : Type u_1} {V : Type u_2} [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module K V] [CharZero K]
  {f : V →ₗ[K] E},
  Function.Injective ⇑f → ∀ (n : ℕ), Function.Injective ⇑(PermPaper4Barriers.Young.packet f n)
```

[`PermPaper4Barriers.Young.packet_kernel`](PermPaper4Barriers/Young.lean#L635)

```lean
PermPaper4Barriers.Young.packet_kernel :
∀ {n : ℕ} {K : Type} [inst : Field K] {E : Type u_1} {V : Type u_2} [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module K V] {α : Type u_4}
  {f : V →ₗ[K] E} {B : PermPaper4Barriers.Band.Sign n → E →ₗ[K] α → K},
  PermPaper4Barriers.Young.lowDegree f B →
    (PermPaper4Barriers.Young.packet f n).range ≤ (PermPaper4Barriers.Young.signed B).ker
```

[`PermPaper4Barriers.Young.signed_loss`](PermPaper4Barriers/Young.lean#L655)

```lean
PermPaper4Barriers.Young.signed_loss :
∀ {n : ℕ} {K : Type} [inst : Field K] {E : Type u_1} {V : Type u_2} {W : Type u_3} [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module K V]
  [inst_5 : AddCommGroup W] [inst_6 : _root_.Module K W] {α : Type u_4} [CharZero K] [FiniteDimensional K V]
  [FiniteDimensional K E] {f : V →ₗ[K] E} {B : PermPaper4Barriers.Band.Sign n → E →ₗ[K] α → K},
  128 ≤ n →
    Function.Injective ⇑f →
      PermPaper4Barriers.Young.lowDegree f B →
        ∀ (J : W →ₗ[K] PermPaper4Barriers.Band.Sign n → E),
          Module.finrank K ↥(PermPaper4Barriers.Young.signed B ∘ₗ J).range +
              2 ^ (PermPaper4Barriers.Young.cut n - 1) * Module.finrank K V ≤
            2 ^ (n - 1) * Module.finrank K E
```

[`PermPaper4Barriers.Young.growth_pos`](PermPaper4Barriers/Young.lean#L673)

```lean
PermPaper4Barriers.Young.growth_pos :
∀ (n : ℕ), 0 < PermPaper4Barriers.Young.growth n
```

[`PermPaper4Barriers.Young.short_loss_factor`](PermPaper4Barriers/Young.lean#L677)

```lean
PermPaper4Barriers.Young.short_loss_factor :
∀ {n : ℕ}, 128 ≤ n → 2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n * PermPaper4Barriers.Young.growth n ≤ 1 / 8
```

[`PermPaper4Barriers.Young.exponential_deficit`](PermPaper4Barriers/Young.lean#L693)

```lean
PermPaper4Barriers.Young.exponential_deficit :
∀ {n : ℕ},
  128 ≤ n → 2 ^ (↑n / 10) * (4 * PermPaper4Barriers.Young.growth n) ≤ 2 ^ (PermPaper4Barriers.Young.cut n - 1)
```

[`PermPaper4Barriers.Young.degree_allowance`](PermPaper4Barriers/Young.lean#L708)

```lean
PermPaper4Barriers.Young.degree_allowance :
∀ {n d : ℕ},
  128 ≤ n →
    d ≤ n - ((n + 1) / 2 - PermPaper4Barriers.Young.cut n) + PermPaper4Barriers.Young.cut n - 1 →
      d + PermPaper4Barriers.Young.cut n + 1 ≤ n
```

[`PermPaper4Barriers.Young.trace_tail`](PermPaper4Barriers/Young.lean#L715)

```lean
PermPaper4Barriers.Young.trace_tail :
∀ {ι : Type u_1} (s : Finset ι) (w : ι → ℝ) (b : ι → YoungDiagram) {n u m : ℕ},
  128 ≤ n →
    PermPaper4Barriers.Young.slots n ≤ u →
      m ≤ n ^ 2 / 1024 →
        (∀ i ∈ s, 0 ≤ w i) →
          ∑ i ∈ s, w i ≤ 1 →
            (∀ i ∈ s, PermPaper4Barriers.Young.boxes (b i) = PermPaper4Barriers.Young.cut n) →
              ↑(m.choose (PermPaper4Barriers.Young.cut n)) *
                  ∑ i ∈ s,
                    w i * (PermPaper4Barriers.Young.schur n (b i) / PermPaper4Barriers.Young.schur u (b i)) ≤
                (1 / 40) ^ PermPaper4Barriers.Young.cut n
```

[`PermPaper4Barriers.Young.surviving_dimension`](PermPaper4Barriers/Young.lean#L743)

```lean
PermPaper4Barriers.Young.surviving_dimension :
∀ {n h : ℕ} {K : Type} [inst : Field K] {F : Type u_2} {V : Type u_3} {G : Type u_5} [inst_1 : AddCommGroup F]
  [inst_2 : _root_.Module K F] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module K V]
  [inst_5 : AddCommGroup G] [inst_6 : _root_.Module K G] {ι : Type u_6} {s : Finset ι}
  {p : ι → PermPaper4Barriers.Young.Group} [FiniteDimensional K V] [FiniteDimensional K F],
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      PermPaper4Barriers.Young.budget s p h →
        ∀ (C : Sym (Fin (n - 1)) (PermPaper4Barriers.Young.cut n) → V →ₗ[K] F) (S : V →ₗ[K] G),
          PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p ≤
              2 * ↑(Module.finrank K V) →
            (∀ (y : Fin (n - 1) → K),
                ↑(Module.finrank K ↥(PermPaper4Barriers.Young.family C y).range) ≤
                  2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n * ↑(Module.finrank K V)) →
              ↑(Module.finrank K ↥S.range) ≤
                  2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n *
                    PermPaper4Barriers.Young.singleSum n (n ^ 2) s p →
                PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p ≤
                  4 * ↑(Module.finrank K ↥(PermPaper4Barriers.Young.survivors n C S))
```

[`PermPaper4Barriers.Young.quadratic_rank_reduction`](PermPaper4Barriers/Young.lean#L768)

```lean
PermPaper4Barriers.Young.quadratic_rank_reduction :
∀ {n h : ℕ} {K : Type} [inst : Field K] {E : Type u_1} {F : Type u_2} {V : Type u_3} {W : Type u_4}
  {G : Type u_5} [inst_1 : AddCommGroup E] [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup F]
  [inst_4 : _root_.Module K F] [inst_5 : AddCommGroup V] [inst_6 : _root_.Module K V]
  [inst_7 : AddCommGroup W] [inst_8 : _root_.Module K W] [inst_9 : AddCommGroup G]
  [inst_10 : _root_.Module K G] {ι : Type u_6} {α : Type u_7} {s : Finset ι}
  {p : ι → PermPaper4Barriers.Young.Group} [FiniteDimensional K V] [FiniteDimensional K F]
  [FiniteDimensional K E] [CharZero K],
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      PermPaper4Barriers.Young.budget s p h →
        ∀ (C : Sym (Fin (n - 1)) (PermPaper4Barriers.Young.cut n) → V →ₗ[K] F) (S : V →ₗ[K] G),
          PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p ≤
              2 * ↑(Module.finrank K V) →
            (∀ (y : Fin (n - 1) → K),
                ↑(Module.finrank K ↥(PermPaper4Barriers.Young.family C y).range) ≤
                  2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n * ↑(Module.finrank K V)) →
              ↑(Module.finrank K ↥S.range) ≤
                  2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n *
                    PermPaper4Barriers.Young.singleSum n (n ^ 2) s p →
                ↑(Module.finrank K E) ≤ PermPaper4Barriers.Young.singleSum n (n ^ 2) s p →
                  0 < Module.finrank K E →
                    ∀ (f : ↥(PermPaper4Barriers.Young.survivors n C S) →ₗ[K] E),
                      Function.Injective ⇑f →
                        ∀ (B : PermPaper4Barriers.Band.Sign n → E →ₗ[K] α → K),
                          PermPaper4Barriers.Young.lowDegree f B →
                            ∀ (J : W →ₗ[K] PermPaper4Barriers.Band.Sign n → E),
                              ↑(Module.finrank K ↥(PermPaper4Barriers.Young.signed B ∘ₗ J).range) /
                                  ↑(Module.finrank K E) ≤
                                2 ^ (n - 1) - 2 ^ (↑n / 10)
```

[`PermPaper4Barriers.Young.schur_pos_of_length`](PermPaper4Barriers/Young.lean#L801)

```lean
PermPaper4Barriers.Young.schur_pos_of_length :
∀ {u : ℕ} {b : YoungDiagram}, PermPaper4Barriers.Young.length b ≤ u → 0 < PermPaper4Barriers.Young.schur u b
```

[`PermPaper4Barriers.Young.D_pos_of_length`](PermPaper4Barriers/Young.lean#L809)

```lean
PermPaper4Barriers.Young.D_pos_of_length :
∀ {u : ℕ} {b d : YoungDiagram},
  PermPaper4Barriers.Young.length b + PermPaper4Barriers.Young.length d ≤ u →
    0 < PermPaper4Barriers.Young.D u b d
```

[`PermPaper4Barriers.Young.quadratic_mixed`](PermPaper4Barriers/Young.lean#L828)

```lean
PermPaper4Barriers.Young.quadratic_mixed :
∀ {n h u : ℕ} {b d : YoungDiagram},
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
        PermPaper4Barriers.Young.slots n ≤ u →
          PermPaper4Barriers.Young.schur u b * PermPaper4Barriers.Young.schur u d ≤
            2 * PermPaper4Barriers.Young.D u b d
```

[`PermPaper4Barriers.Young.grouped_ranks`](PermPaper4Barriers/Young.lean#L859)

```lean
PermPaper4Barriers.Young.grouped_ranks :
∀ {n : ℕ} {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι] {E : Type u_3} {F : Type u_4}
  [inst_2 : AddCommGroup E] [inst_3 : _root_.Module K E] [inst_4 : AddCommGroup F]
  [inst_5 : _root_.Module K F] [FiniteDimensional K E] {p : ι → PermPaper4Barriers.Young.Group}
  {P : ι → Type u_5} {X : ι → Type u_6} [inst_7 : (i : ι) → AddCommGroup (P i)]
  [inst_8 : (i : ι) → _root_.Module K (P i)] [inst_9 : (i : ι) → AddCommGroup (X i)]
  [inst_10 : (i : ι) → _root_.Module K (X i)] [∀ (i : ι), FiniteDimensional K (P i)]
  [∀ (i : ι), FiniteDimensional K (X i)] (MP MX : E →ₗ[K] F) (A : E →ₗ[K] (i : ι) → P i)
  (B : ((i : ι) → P i) →ₗ[K] F) (L : ((i : ι) → X i) →ₗ[K] E),
  (∀ (i : ι),
      ↑(Module.finrank K (P i)) = ↑(n.choose (p i).k) * PermPaper4Barriers.Young.term n (n ^ 2) (p i)) →
    (∀ (i : ι),
        ↑(Module.finrank K (X i)) =
          PermPaper4Barriers.Young.term n (PermPaper4Barriers.Young.slots n) (p i)) →
      MP = B ∘ₗ A →
        Function.Injective ⇑(MX ∘ₗ L) →
          PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) Finset.univ p ≤
              ↑(Module.finrank K ↥MX.range) ∧
            ↑(Module.finrank K ↥MP.range) ≤ PermPaper4Barriers.Young.permSum n Finset.univ p
```

[`PermPaper4Barriers.Young.grouped_max`](PermPaper4Barriers/Young.lean#L886)

```lean
PermPaper4Barriers.Young.grouped_max :
∀ {n : ℕ} {ι : Type u_2} [inst : Fintype ι] {p : ι → PermPaper4Barriers.Young.Group} {d r : ℝ},
  (∀ (i : ι),
      PermPaper4Barriers.Young.length (p i).b + PermPaper4Barriers.Young.length (p i).d ≤
        PermPaper4Barriers.Young.slots n) →
    (∃ i, 0 < (p i).multRank) →
      0 < r →
        PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) Finset.univ p ≤ r →
          d ≤ PermPaper4Barriers.Young.permSum n Finset.univ p →
            ∃ i, 0 < (p i).multRank ∧ d / r ≤ PermPaper4Barriers.Young.groupRatio n (p i)
```

[`PermPaper4Barriers.Young.mixed_swap`](PermPaper4Barriers/Young.lean#L923)

```lean
PermPaper4Barriers.Young.mixed_swap :
∀ (u : ℕ) (b d : YoungDiagram), PermPaper4Barriers.Young.mixed u d b = PermPaper4Barriers.Young.mixed u b d
```

[`PermPaper4Barriers.Young.transpose_term`](PermPaper4Barriers/Young.lean#L937)

```lean
PermPaper4Barriers.Young.transpose_term :
∀ (p : PermPaper4Barriers.Young.Group) (n u : ℕ),
  p.k ≤ n →
    PermPaper4Barriers.Young.term n u (PermPaper4Barriers.Young.transpose n p) =
      PermPaper4Barriers.Young.term n u p
```

[`PermPaper4Barriers.Young.transpose_budget`](PermPaper4Barriers/Young.lean#L942)

```lean
PermPaper4Barriers.Young.transpose_budget :
∀ {ι : Type u_1} {s : Finset ι} {p : ι → PermPaper4Barriers.Young.Group} {h : ℕ} (n : ℕ),
  PermPaper4Barriers.Young.budget s p h →
    PermPaper4Barriers.Young.budget s (PermPaper4Barriers.Young.transpose n ∘ p) h
```

[`PermPaper4Barriers.Young.orientation`](PermPaper4Barriers/Young.lean#L954)

```lean
PermPaper4Barriers.Young.orientation :
∀ {ι : Type u_1} {s : Finset ι} {p : ι → PermPaper4Barriers.Young.Group} {n : ℕ},
  (∀ i ∈ s, (p i).k ≤ n) →
    (∀ i ∈ s,
        PermPaper4Barriers.Young.length (p i).b + PermPaper4Barriers.Young.length (p i).d ≤
          PermPaper4Barriers.Young.slots n) →
      PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p ≤
          2 * PermPaper4Barriers.Young.heavy n s p ∨
        PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s
            (PermPaper4Barriers.Young.transpose n ∘ p) ≤
          2 * PermPaper4Barriers.Young.heavy n s (PermPaper4Barriers.Young.transpose n ∘ p)
```

[`PermPaper4Barriers.Young.trace_to_mixed`](PermPaper4Barriers/Young.lean#L979)

```lean
PermPaper4Barriers.Young.trace_to_mixed :
∀ {ι : Type u_1} (s : Finset ι) (w : ι → ℝ) (ν : ι → YoungDiagram) {n u m h : ℕ} {b d : YoungDiagram} {r : ℝ},
  128 ≤ n →
    PermPaper4Barriers.Young.slots n ≤ u →
      h ≤ n ^ 2 / 1024 →
        PermPaper4Barriers.Young.boxes b + PermPaper4Barriers.Young.boxes d ≤ h →
          m ≤ h →
            (∀ i ∈ s, 0 ≤ w i) →
              ∑ i ∈ s, w i ≤ 1 →
                (∀ i ∈ s, PermPaper4Barriers.Young.boxes (ν i) = PermPaper4Barriers.Young.cut n) →
                  r ≤
                      (↑(m.choose (PermPaper4Barriers.Young.cut n)) *
                          ∑ i ∈ s,
                            w i *
                              (PermPaper4Barriers.Young.schur n (ν i) /
                                PermPaper4Barriers.Young.schur u (ν i))) *
                        (PermPaper4Barriers.Young.schur u b * PermPaper4Barriers.Young.schur u d) →
                    r ≤ 2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n * PermPaper4Barriers.Young.D u b d
```

[`PermPaper4Barriers.Young.strict_deficit`](PermPaper4Barriers/Young.lean#L996)

```lean
PermPaper4Barriers.Young.strict_deficit :
∀ {n : ℕ} {q : ℝ}, q ≤ 2 ^ (n - 1) - 2 ^ (↑n / 10) → q < 2 ^ (n - 1)
```

</details>

<details>
<summary>PermPaper4Barriers.YoungLimit · 3 条源码定理 · 3 个内核声明</summary>

[`PermPaper4Barriers.Young.log_control`](PermPaper4Barriers/YoungLimit.lean#L11)

```lean
PermPaper4Barriers.Young.log_control :
∀ {h : ℕ → ℕ} {ε : ℝ},
  0 < ε →
    ε ≤ 1 / 2 →
      (∀ᶠ (n : ℕ) in Filter.atTop, ↑(h n) ≤ (1 / 2 - ε) * ↑n * Real.log ↑n) →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          (1 - ε) * ↑n ^ 2 ≤ PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) (h n) ∧
            ↑(h n) ≤ PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) (h n)
```

[`PermPaper4Barriers.Young.logarithmic_bound`](PermPaper4Barriers/YoungLimit.lean#L34)

```lean
PermPaper4Barriers.Young.logarithmic_bound :
∀ {n h : ℕ} {ε : ℝ},
  1 ≤ n →
    0 < ε →
      ε ≤ 1 / 2 →
        ↑h ≤ (1 / 2 - ε) * ↑n * Real.log ↑n →
          (1 - ε) * ↑n ^ 2 ≤ PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h →
            ↑h ≤ PermPaper4Barriers.Young.floorContent (PermPaper4Barriers.Young.slots n) h →
              PermPaper4Barriers.Young.ceiling (PermPaper4Barriers.Young.slots n) n h ≤
                2 * ↑n ^ (1 / 2 - ε / 2)
```

[`PermPaper4Barriers.Young.log_decay`](PermPaper4Barriers/YoungLimit.lean#L64)

```lean
PermPaper4Barriers.Young.log_decay :
∀ {h : ℕ → ℕ} {ε : ℝ},
  0 < ε →
    (∀ᶠ (n : ℕ) in Filter.atTop, ↑(h n) ≤ (1 / 2 - ε) * ↑n * Real.log ↑n) →
      Filter.Tendsto
        (fun n =>
          ↑(PermPaper4Barriers.Band.central n) *
              PermPaper4Barriers.Young.ceiling (PermPaper4Barriers.Young.slots n) n (h n) /
            2 ^ (n - 1))
        Filter.atTop (nhds 0)
```

</details>

<details>
<summary>PermPaper4Barriers.YoungPhysical · 3 条源码定理 · 14 个内核声明</summary>

[`PermPaper4Barriers.Young.signed_rank`](PermPaper4Barriers/YoungPhysical.lean#L33)

```lean
PermPaper4Barriers.Young.signed_rank :
∀ {n : ℕ} {K A B : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype A]
  (N : PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K] Matrix B A K)
  (L : PermPaper4Barriers.Band.Sign n → (B → K) ≃ₗ[K] B → K)
  (R : PermPaper4Barriers.Band.Sign n → (A → K) ≃ₗ[K] A → K),
  PermPaper4Barriers.Young.shearCovariant N L R →
    (N (PermPaper4Barriers.Grad.target K n)).rank =
      Module.finrank K
        ↥(PermPaper4Barriers.Young.signed (PermPaper4Barriers.Young.outgoing N L) ∘ₗ
              PermPaper4Barriers.Young.incoming N R).range
```

[`PermPaper4Barriers.Young.orbit_low`](PermPaper4Barriers/YoungPhysical.lean#L50)

```lean
PermPaper4Barriers.Young.orbit_low :
∀ {n : ℕ} {K A B : Type} [inst : Field K] [inst_1 : Fintype A]
  (N : PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K] Matrix B A K)
  {v : ↥(PermPaper4Barriers.Young.origin N).range},
  128 ≤ n →
    ∀ (L : PermPaper4Barriers.Band.Sign n → (B → K) ≃ₗ[K] B → K) (i : B) {ι : Type} [inst_2 : Fintype ι]
      (d : ι → ℕ) (P Q : ι → MvPolynomial (Fin (n - 1)) K),
      (∀ (j : ι), (n + 1) / 2 - PermPaper4Barriers.Young.cut n ≤ d j ∧ d j ≤ n) →
        (∀ (j : ι), (P j).totalDegree ≤ n - d j) →
          (∀ (j : ι), (Q j).totalDegree < PermPaper4Barriers.Young.cut n) →
            (∀ (s : PermPaper4Barriers.Band.Sign n),
                (L s) (↑v) i =
                  ∑ j,
                    (MvPolynomial.eval (PermPaper4Barriers.Band.bit K s)) (P j) *
                      (MvPolynomial.eval (PermPaper4Barriers.Band.bit K s)) (Q j)) →
              ∃ p,
                p.totalDegree + PermPaper4Barriers.Young.cut n + 1 ≤ n ∧
                  ∀ (s : PermPaper4Barriers.Band.Sign n),
                    (PermPaper4Barriers.Young.outgoing N L s) v i =
                      (MvPolynomial.eval (PermPaper4Barriers.Band.bit K s)) p
```

[`PermPaper4Barriers.Young.permanent_reduction`](PermPaper4Barriers/YoungPhysical.lean#L82)

```lean
PermPaper4Barriers.Young.permanent_reduction :
∀ {n h : ℕ} {K A B : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype A] [Fintype B]
  (N : PermPaper4Barriers.Grad.Forms (PermPaper4Barriers.Band.Cell n) K n →ₗ[K] Matrix B A K) {V F G : Type}
  [inst_4 : AddCommGroup V] [inst_5 : _root_.Module K V] [FiniteDimensional K V] [inst_7 : AddCommGroup F]
  [inst_8 : _root_.Module K F] [FiniteDimensional K F] [inst_10 : AddCommGroup G]
  [inst_11 : _root_.Module K G] {ι : Type} {s : Finset ι} {p : ι → PermPaper4Barriers.Young.Group},
  128 ≤ n →
    h ≤ n ^ 2 / 1024 →
      N ≠ 0 →
        PermPaper4Barriers.Young.budget s p h →
          ∀ (L : PermPaper4Barriers.Band.Sign n → (B → K) ≃ₗ[K] B → K)
            (R : PermPaper4Barriers.Band.Sign n → (A → K) ≃ₗ[K] A → K),
            PermPaper4Barriers.Young.shearCovariant N L R →
              ∀ (C : Sym (Fin (n - 1)) (PermPaper4Barriers.Young.cut n) → V →ₗ[K] F) (S : V →ₗ[K] G),
                PermPaper4Barriers.Young.singleSum n (PermPaper4Barriers.Young.slots n) s p ≤
                    2 * ↑(Module.finrank K V) →
                  (∀ (y : Fin (n - 1) → K),
                      ↑(Module.finrank K ↥(PermPaper4Barriers.Young.family C y).range) ≤
                        2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n * ↑(Module.finrank K V)) →
                    ↑(Module.finrank K ↥S.range) ≤
                        2 * (1 / 40) ^ PermPaper4Barriers.Young.cut n *
                          PermPaper4Barriers.Young.singleSum n (n ^ 2) s p →
                      ↑(Module.finrank K ↥(PermPaper4Barriers.Young.origin N).range) ≤
                          PermPaper4Barriers.Young.singleSum n (n ^ 2) s p →
                        ∀ (lift : V →ₗ[K] A → K),
                          Function.Injective ⇑(PermPaper4Barriers.Young.origin N ∘ₗ lift) →
                            (∀ x ∈ PermPaper4Barriers.Young.survivors n C S,
                                ∀ (i : B),
                                  ∃ r d P Q,
                                    (∀ (j : Fin r),
                                        (n + 1) / 2 - PermPaper4Barriers.Young.cut n ≤ d j ∧ d j ≤ n) ∧
                                      (∀ (j : Fin r), (P j).totalDegree ≤ n - d j) ∧
                                        (∀ (j : Fin r), (Q j).totalDegree < PermPaper4Barriers.Young.cut n) ∧
                                          ∀ (t : PermPaper4Barriers.Band.Sign n),
                                            (L t) ((PermPaper4Barriers.Young.origin N) (lift x)) i =
                                              ∑ j,
                                                (MvPolynomial.eval (PermPaper4Barriers.Band.bit K t)) (P j) *
                                                  (MvPolynomial.eval (PermPaper4Barriers.Band.bit K t))
                                                    (Q j)) →
                              PermPaper4Barriers.Band.quotient N ≤ 2 ^ (n - 1) - 2 ^ (↑n / 10)
```

</details>


### 定理 2(2)　深图剪枝与所需表示资料

<details>
<summary>PermPaper4Barriers.Deep · 23 条源码定理 · 73 个内核声明</summary>

[`PermPaper4Barriers.Deep.all_twists`](PermPaper4Barriers/Deep.lean#L45)

```lean
PermPaper4Barriers.Deep.all_twists :
∀ {q n H : ℕ},
  2 ≤ n →
    ∀ {x y : Fin (q + 2) → ℕ},
      PermPaper4Barriers.Deep.Separated (H + 2 * n + 2) x →
        (∀ (i : Fin (q + 2)), y i ≤ x i + n) →
          ∀ (z : ℤ),
            q + 2 - n < PermPaper4Barriers.Deep.lengths x y z ∧ H < PermPaper4Barriers.Deep.boxes x y z
```

[`PermPaper4Barriers.Deep.Shape.part_le`](PermPaper4Barriers/Deep.lean#L74)

```lean
PermPaper4Barriers.Deep.Shape.part_le :
∀ {D N : ℕ} {x : Fin N → ℕ}, PermPaper4Barriers.Deep.Shape D x → ∀ (i : Fin N), x i ≤ D
```

[`PermPaper4Barriers.Deep.one_gap_card`](PermPaper4Barriers/Deep.lean#L79)

```lean
PermPaper4Barriers.Deep.one_gap_card :
∀ {q D L : ℕ} (s : Finset (Fin (q + 2) → ℕ)),
  (∀ x ∈ s, PermPaper4Barriers.Deep.Shape D x) →
    ∀ (i : Fin (q + 1)), (∀ x ∈ s, x i.castSucc ≤ x i.succ + L) → s.card ≤ (L + 1) * (D + 1) ^ q
```

[`PermPaper4Barriers.Deep.deleted_card`](PermPaper4Barriers/Deep.lean#L122)

```lean
PermPaper4Barriers.Deep.deleted_card :
∀ {q D L : ℕ} (s : Finset (Fin (q + 2) → ℕ)),
  (∀ x ∈ s, PermPaper4Barriers.Deep.Shape D x) →
    (∀ x ∈ s, ¬PermPaper4Barriers.Deep.Separated L x) → s.card ≤ (q + 1) * (L + 1) * (D + 1) ^ q
```

[`PermPaper4Barriers.Deep.weyl_le`](PermPaper4Barriers/Deep.lean#L143)

```lean
PermPaper4Barriers.Deep.weyl_le :
∀ {D N : ℕ} {x : Fin N → ℕ},
  PermPaper4Barriers.Deep.Shape D x → PermPaper4Barriers.Deep.weyl x ≤ (↑D + 1) ^ N.choose 2
```

[`PermPaper4Barriers.Deep.weyl_nonneg`](PermPaper4Barriers/Deep.lean#L165)

```lean
PermPaper4Barriers.Deep.weyl_nonneg :
∀ {N : ℕ} (x : Fin N → ℕ), 0 ≤ PermPaper4Barriers.Deep.weyl x
```

[`PermPaper4Barriers.Deep.deleted_mass`](PermPaper4Barriers/Deep.lean#L171)

```lean
PermPaper4Barriers.Deep.deleted_mass :
∀ {q D L : ℕ} (s : Finset (Fin (q + 2) → ℕ)),
  (∀ x ∈ s, PermPaper4Barriers.Deep.Shape D x) →
    (∀ x ∈ s, ¬PermPaper4Barriers.Deep.Separated L x) →
      ∑ x ∈ s, PermPaper4Barriers.Deep.weyl x ^ 2 ≤ ↑(PermPaper4Barriers.Deep.envelope (q + 2) L D)
```

[`_private.PermPaper4Barriers.Deep.0.PermPaper4Barriers.Deep.asc_normalized`](PermPaper4Barriers/Deep.lean#L199)

```lean
_private.PermPaper4Barriers.Deep.0.PermPaper4Barriers.Deep.asc_normalized :
∀ (k h : ℕ), Filter.Tendsto (fun D => ↑((D + h + 1).ascFactorial k) / (↑D + 1) ^ k) Filter.atTop (nhds 1)
```

[`PermPaper4Barriers.Deep.hilbert_normalized`](PermPaper4Barriers/Deep.lean#L219)

```lean
PermPaper4Barriers.Deep.hilbert_normalized :
∀ (N h : ℕ),
  Filter.Tendsto (fun D => ↑(PermPaper4Barriers.Deep.hilbert N (D + h)) / (↑D + 1) ^ (N ^ 2 - 1)) Filter.atTop
    (nhds (↑(N ^ 2 - 1).factorial)⁻¹)
```

[`PermPaper4Barriers.Deep.envelope_normalized`](PermPaper4Barriers/Deep.lean#L233)

```lean
PermPaper4Barriers.Deep.envelope_normalized :
∀ {N : ℕ},
  2 ≤ N →
    ∀ (L : ℕ),
      Filter.Tendsto (fun D => ↑(PermPaper4Barriers.Deep.envelope N L D) / (↑D + 1) ^ (N ^ 2 - 1))
        Filter.atTop (nhds 0)
```

[`PermPaper4Barriers.Deep.deleted_fraction`](PermPaper4Barriers/Deep.lean#L249)

```lean
PermPaper4Barriers.Deep.deleted_fraction :
∀ {N : ℕ},
  2 ≤ N →
    ∀ (L : ℕ),
      Filter.Tendsto
        (fun D => ↑(PermPaper4Barriers.Deep.envelope N L D) / ↑(PermPaper4Barriers.Deep.hilbert N D))
        Filter.atTop (nhds 0)
```

[`PermPaper4Barriers.Deep.estimate_limit`](PermPaper4Barriers/Deep.lean#L264)

```lean
PermPaper4Barriers.Deep.estimate_limit :
∀ {N : ℕ},
  2 ≤ N →
    ∀ (n L : ℕ) (d R c : ℝ),
      0 < R →
        Filter.Tendsto (fun D => PermPaper4Barriers.Deep.estimate N n L D d R c) Filter.atTop (nhds (d / R))
```

[`PermPaper4Barriers.Deep.restrict_rank`](PermPaper4Barriers/Deep.lean#L285)

```lean
PermPaper4Barriers.Deep.restrict_rank :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [FiniteDimensional K E] [inst_4 : AddCommGroup F] [inst_5 : _root_.Module K F]
  [inst_6 : AddCommGroup G] [inst_7 : _root_.Module K G] (f : E →ₗ[K] F) (test : E →ₗ[K] G),
  Module.finrank K ↥(f.domRestrict test.ker).range ≤ Module.finrank K ↥f.range ∧
    Module.finrank K ↥f.range ≤
      Module.finrank K ↥(f.domRestrict test.ker).range + Module.finrank K ↥test.range
```

[`PermPaper4Barriers.Deep.mem_deleted`](PermPaper4Barriers/Deep.lean#L310)

```lean
PermPaper4Barriers.Deep.mem_deleted :
∀ {q D L : ℕ} {x : Fin (q + 2) → ℕ},
  x ∈ PermPaper4Barriers.Deep.deleted q L D ↔
    PermPaper4Barriers.Deep.Shape D x ∧ ¬PermPaper4Barriers.Deep.Separated L x
```

[`PermPaper4Barriers.Deep.cauchy_rank_loss`](PermPaper4Barriers/Deep.lean#L322)

```lean
PermPaper4Barriers.Deep.cauchy_rank_loss :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [FiniteDimensional K E] [inst_4 : AddCommGroup F] [inst_5 : _root_.Module K F]
  {q D L c : ℕ} {V : ↥(PermPaper4Barriers.Deep.deleted q L D) → Type u_5}
  [inst_6 : (x : ↥(PermPaper4Barriers.Deep.deleted q L D)) → AddCommGroup (V x)]
  [inst_7 : (x : ↥(PermPaper4Barriers.Deep.deleted q L D)) → _root_.Module K (V x)]
  [∀ (x : ↥(PermPaper4Barriers.Deep.deleted q L D)), FiniteDimensional K (V x)],
  (∀ (x : ↥(PermPaper4Barriers.Deep.deleted q L D)),
      ↑(Module.finrank K (V x)) ≤ ↑c * PermPaper4Barriers.Deep.weyl ↑x ^ 2) →
    ∀ (test : E →ₗ[K] (x : ↥(PermPaper4Barriers.Deep.deleted q L D)) → V x) (f : E →ₗ[K] F),
      Module.finrank K ↥f.range ≤
        Module.finrank K ↥(f.domRestrict test.ker).range + c * PermPaper4Barriers.Deep.envelope (q + 2) L D
```

[`PermPaper4Barriers.Deep.splitMax_pos`](PermPaper4Barriers/Deep.lean#L345)

```lean
PermPaper4Barriers.Deep.splitMax_pos :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [FiniteDimensional K E] [inst_4 : AddCommGroup F] [inst_5 : _root_.Module K F]
  {B : Type u_5} {ι : Type u_6} [inst_6 : AddCommGroup B] [inst_7 : _root_.Module K B] (M : B →ₗ[K] E →ₗ[K] F)
  (split : ι → B),
  ∀ P ∈ Submodule.span K (Set.range split),
    0 < Module.finrank K ↥(M P).range → 0 < PermPaper4Barriers.Deep.splitMax M split
```

[`PermPaper4Barriers.Deep.prune_apply`](PermPaper4Barriers/Deep.lean#L368)

```lean
PermPaper4Barriers.Deep.prune_apply :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [inst_3 : AddCommGroup F] [inst_4 : _root_.Module K F]
  [inst_5 : AddCommGroup G] [inst_6 : _root_.Module K G] {B : Type u_5} [inst_7 : AddCommGroup B]
  [inst_8 : _root_.Module K B] (M : B →ₗ[K] E →ₗ[K] F) (test : E →ₗ[K] G) (b : B),
  (PermPaper4Barriers.Deep.prune M test) b = (M b).domRestrict test.ker
```

[`PermPaper4Barriers.Deep.hilbert_pos`](PermPaper4Barriers/Deep.lean#L374)

```lean
PermPaper4Barriers.Deep.hilbert_pos :
∀ (N D : ℕ), 0 < PermPaper4Barriers.Deep.hilbert N D
```

[`PermPaper4Barriers.Deep.prune_threshold`](PermPaper4Barriers/Deep.lean#L380)

```lean
PermPaper4Barriers.Deep.prune_threshold :
∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module K E] [FiniteDimensional K E] [inst_4 : AddCommGroup F] [inst_5 : _root_.Module K F]
  {B : Type u_5} {ι : Type u_6} [inst_6 : AddCommGroup B] [inst_7 : _root_.Module K B] {q D L n c d R : ℕ}
  {θ : ℝ} {V : ↥(PermPaper4Barriers.Deep.deleted q L D) → Type u_7}
  [inst_8 : (x : ↥(PermPaper4Barriers.Deep.deleted q L D)) → AddCommGroup (V x)]
  [inst_9 : (x : ↥(PermPaper4Barriers.Deep.deleted q L D)) → _root_.Module K (V x)]
  [∀ (x : ↥(PermPaper4Barriers.Deep.deleted q L D)), FiniteDimensional K (V x)],
  (∀ (x : ↥(PermPaper4Barriers.Deep.deleted q L D)),
      ↑(Module.finrank K (V x)) ≤ ↑c * PermPaper4Barriers.Deep.weyl ↑x ^ 2) →
    ∀ (test : E →ₗ[K] (x : ↥(PermPaper4Barriers.Deep.deleted q L D)) → V x) (M : B →ₗ[K] E →ₗ[K] F)
      (split : ι → B),
      ∀ P ∈ Submodule.span K (Set.range split),
        d * PermPaper4Barriers.Deep.hilbert (q + 2) D ≤ Module.finrank K ↥(M P).range →
          (∀ (i : ι),
              Module.finrank K ↥(M (split i)).range ≤ R * PermPaper4Barriers.Deep.hilbert (q + 2) (D + n)) →
            0 < R →
              0 ≤ θ →
                θ < PermPaper4Barriers.Deep.estimate (q + 2) n L D ↑d ↑R ↑c →
                  0 < PermPaper4Barriers.Deep.splitMax (PermPaper4Barriers.Deep.prune M test) split ∧
                    θ < PermPaper4Barriers.Deep.quotient (PermPaper4Barriers.Deep.prune M test) split P
```

[`PermPaper4Barriers.Deep.mem_partitions`](PermPaper4Barriers/Deep.lean#L417)

```lean
PermPaper4Barriers.Deep.mem_partitions :
∀ {q D : ℕ} {x : Fin (q + 2) → ℕ},
  x ∈ PermPaper4Barriers.Deep.partitions q D ↔ PermPaper4Barriers.Deep.Shape D x
```

[`PermPaper4Barriers.Deep.retained_iff`](PermPaper4Barriers/Deep.lean#L443)

```lean
PermPaper4Barriers.Deep.retained_iff :
∀ {q D L : ℕ} {K : Type u_1} [inst : Field K] {V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type u_4}
  [inst_1 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
  [inst_2 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
  (a : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x),
  a ∈ (PermPaper4Barriers.Deep.deletion K L V).ker ↔
    ∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)), a x ≠ 0 → PermPaper4Barriers.Deep.Separated L ↑x
```

[`PermPaper4Barriers.Deep.pruned_block`](PermPaper4Barriers/Deep.lean#L473)

```lean
PermPaper4Barriers.Deep.pruned_block :
∀ {q D n : ℕ} {K : Type u_1} {B : Type u_2} [inst : Field K] [inst_1 : AddCommGroup B]
  [inst_2 : _root_.Module K B] {V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type u_4}
  [inst_3 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
  [inst_4 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
  {W : ↥(PermPaper4Barriers.Deep.partitions q (D + n)) → Type u_5}
  [inst_5 : (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → AddCommGroup (W y)]
  [inst_6 : (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → _root_.Module K (W y)] {H : ℕ},
  2 ≤ n →
    ∀
      (M :
        B →ₗ[K]
          ((x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x) →ₗ[K]
            (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → W y),
      (∀ (b : B) (x : ↥(PermPaper4Barriers.Deep.partitions q D))
          (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) (v : V x),
          (M b) (Pi.single x v) y ≠ 0 → ∀ (i : Fin (q + 2)), ↑y i ≤ ↑x i + n) →
        ∀ (b : B) (x : ↥(PermPaper4Barriers.Deep.partitions q D))
          (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) (v : V x)
          (hx : PermPaper4Barriers.Deep.Separated (H + 2 * n + 2) ↑x),
          ((PermPaper4Barriers.Deep.prune M (PermPaper4Barriers.Deep.deletion K (H + 2 * n + 2) V)) b)
                ((PermPaper4Barriers.Deep.keptInclusion K V x hx) v) y ≠
              0 →
            ∀ (z : ℤ),
              q + 2 - n < PermPaper4Barriers.Deep.lengths (↑x) (↑y) z ∧
                H < PermPaper4Barriers.Deep.boxes (↑x) (↑y) z
```

[`PermPaper4Barriers.Deep.indexed_threshold`](PermPaper4Barriers/Deep.lean#L486)

```lean
PermPaper4Barriers.Deep.indexed_threshold :
∀ {K : Type u_1} {B : Type u_2} {ι : Type u_3} [inst : Field K] [inst_1 : AddCommGroup B]
  [inst_2 : _root_.Module K B] {H c d R : ℕ} (q n : ℕ),
  0 < R →
    ∀ {θ : ℝ},
      0 ≤ θ →
        θ < ↑d / ↑R →
          ∀ᶠ (D : ℕ) in Filter.atTop,
            ∀ (V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type)
              [inst_3 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
              [inst_4 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
              [∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)), FiniteDimensional K (V x)] (F : Type)
              [inst_6 : AddCommGroup F] [inst_7 : _root_.Module K F]
              (M : B →ₗ[K] ((x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x) →ₗ[K] F) (split : ι → B)
              (P : B),
              (∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)),
                  ↑(Module.finrank K (V x)) ≤ ↑c * PermPaper4Barriers.Deep.weyl ↑x ^ 2) →
                P ∈ Submodule.span K (Set.range split) →
                  d * PermPaper4Barriers.Deep.hilbert (q + 2) D ≤ Module.finrank K ↥(M P).range →
                    (∀ (i : ι),
                        Module.finrank K ↥(M (split i)).range ≤
                          R * PermPaper4Barriers.Deep.hilbert (q + 2) (D + n)) →
                      0 <
                          PermPaper4Barriers.Deep.splitMax
                            (PermPaper4Barriers.Deep.prune M
                              (PermPaper4Barriers.Deep.deletion K (H + 2 * n + 2) V))
                            split ∧
                        θ <
                          PermPaper4Barriers.Deep.quotient
                            (PermPaper4Barriers.Deep.prune M
                              (PermPaper4Barriers.Deep.deletion K (H + 2 * n + 2) V))
                            split P
```

</details>

<details>
<summary>PermPaper4Barriers.DeepAmplification · 6 条源码定理 · 25 个内核声明</summary>

[`PermPaper4Barriers.Deep.piece_finrank`](PermPaper4Barriers/DeepAmplification.lean#L25)

```lean
PermPaper4Barriers.Deep.piece_finrank :
∀ {I : Type} [inst : Fintype I] {N : ℕ} (K : Type) [inst_1 : Field K] (D : ℕ),
  1 ≤ N →
    Fintype.card I = N ^ 2 →
      Module.finrank K (PermPaper4Barriers.Deep.Piece I K D) = PermPaper4Barriers.Deep.hilbert N D
```

[`PermPaper4Barriers.Deep.amplify_apply`](PermPaper4Barriers/DeepAmplification.lean#L59)

```lean
PermPaper4Barriers.Deep.amplify_apply :
∀ {K I A B : Type} [inst : Field K] [inst_1 : Fintype A] {n : ℕ} (D : ℕ) (M : Matrix B A (MvPolynomial I K))
  (h : ∀ (b : B) (a : A), (M b a).IsHomogeneous n) (x : A → PermPaper4Barriers.Deep.Piece I K D) (b : B),
  ↑((PermPaper4Barriers.Deep.amplify D M h) x b) = M.mulVec (fun i => ↑(x i)) b
```

[`PermPaper4Barriers.Deep.amplify_lower`](PermPaper4Barriers/DeepAmplification.lean#L63)

```lean
PermPaper4Barriers.Deep.amplify_lower :
∀ {K I A B : Type} [inst : Field K] [Fintype I] [inst_2 : Fintype A] [Fintype B] {n : ℕ} (D : ℕ)
  (M : Matrix B A (MvPolynomial I K)) (h : ∀ (b : B) (a : A), (M b a).IsHomogeneous n) (g : I → K),
  (M.map ⇑(MvPolynomial.eval g)).rank * Module.finrank K (PermPaper4Barriers.Deep.Piece I K D) ≤
    Module.finrank K ↥(PermPaper4Barriers.Deep.amplify D M h).range
```

[`PermPaper4Barriers.Deep.amplify_upper`](PermPaper4Barriers/DeepAmplification.lean#L105)

```lean
PermPaper4Barriers.Deep.amplify_upper :
∀ {K I A B : Type} [inst : Field K] [Fintype I] [inst_2 : Fintype A] [Fintype B] {n : ℕ} [Infinite K] (D : ℕ)
  (M : Matrix B A (MvPolynomial I K)) (h : ∀ (b : B) (a : A), (M b a).IsHomogeneous n) {R : ℕ},
  (∀ (g : I → K), (M.map ⇑(MvPolynomial.eval g)).rank ≤ R) →
    Module.finrank K ↥(PermPaper4Barriers.Deep.amplify D M h).range ≤
      R * Module.finrank K (PermPaper4Barriers.Deep.Piece I K (D + n))
```

[`PermPaper4Barriers.Deep.inBlocks_rank`](PermPaper4Barriers/DeepAmplification.lean#L192)

```lean
PermPaper4Barriers.Deep.inBlocks_rank :
∀ {K I A B : Type} [inst : Field K] [inst_1 : Fintype A] {n : ℕ} {U : Type} [inst_2 : AddCommGroup U]
  [inst_3 : _root_.Module K U] {X Y : Type} [inst_4 : AddCommGroup X] [inst_5 : _root_.Module K X]
  [inst_6 : AddCommGroup Y] [inst_7 : _root_.Module K Y] (D : ℕ) (M : U →ₗ[K] Matrix B A (MvPolynomial I K))
  (h : ∀ (u : U) (b : B) (a : A), (M u b a).IsHomogeneous n)
  (e : (A → PermPaper4Barriers.Deep.Piece I K D) ≃ₗ[K] X)
  (f : (B → PermPaper4Barriers.Deep.Piece I K (D + n)) ≃ₗ[K] Y) (u : U),
  Module.finrank K ↥((PermPaper4Barriers.Deep.inBlocks D M h e f) u).range =
    Module.finrank K ↥(PermPaper4Barriers.Deep.amplify D (M u) ⋯).range
```

[`PermPaper4Barriers.Deep.amplified_pruning`](PermPaper4Barriers/DeepAmplification.lean#L210)

```lean
PermPaper4Barriers.Deep.amplified_pruning :
∀ {K I A B : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : Fintype A] [Fintype B] {n : ℕ} {U ι : Type}
  [inst_4 : AddCommGroup U] [inst_5 : _root_.Module K U] [Infinite K] (q H : ℕ),
  2 ≤ n →
    Fintype.card I = (q + 2) ^ 2 →
      ∀ (M : U →ₗ[K] Matrix B A (MvPolynomial I K)) (h : ∀ (u : U) (b : B) (a : A), (M u b a).IsHomogeneous n)
        (split : ι → U),
        ∀ P ∈ Submodule.span K (Set.range split),
          ∀ {R : ℕ},
            0 < R →
              (∀ (i : ι) (g : I → K), ((M (split i)).map ⇑(MvPolynomial.eval g)).rank ≤ R) →
                ∀ (g₀ : I → K) {θ : ℝ},
                  0 ≤ θ →
                    θ < ↑((M P).map ⇑(MvPolynomial.eval g₀)).rank / ↑R →
                      ∀ᶠ (D : ℕ) in Filter.atTop,
                        ∀ (V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type)
                          [inst_7 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
                          [inst_8 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
                          [∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)), FiniteDimensional K (V x)]
                          (W : ↥(PermPaper4Barriers.Deep.partitions q (D + n)) → Type)
                          [inst_10 :
                            (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → AddCommGroup (W y)]
                          [inst_11 :
                            (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → _root_.Module K (W y)]
                          (e :
                            (A → PermPaper4Barriers.Deep.Piece I K D) ≃ₗ[K]
                              (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x)
                          (f :
                            (B → PermPaper4Barriers.Deep.Piece I K (D + n)) ≃ₗ[K]
                              (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → W y),
                          (∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)),
                              ↑(Module.finrank K (V x)) ≤
                                ↑(Fintype.card A) * PermPaper4Barriers.Deep.weyl ↑x ^ 2) →
                            (∀ (b : U) (x : ↥(PermPaper4Barriers.Deep.partitions q D))
                                (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) (v : V x),
                                ((PermPaper4Barriers.Deep.inBlocks D M h e f) b) (Pi.single x v) y ≠ 0 →
                                  ∀ (i : Fin (q + 2)), ↑y i ≤ ↑x i + n) →
                              have T :=
                                PermPaper4Barriers.Deep.prune (PermPaper4Barriers.Deep.inBlocks D M h e f)
                                  (PermPaper4Barriers.Deep.deletion K (H + 2 * n + 2) V);
                              0 < PermPaper4Barriers.Deep.splitMax T split ∧
                                θ < PermPaper4Barriers.Deep.quotient T split P ∧
                                  ∀ (b : U) (x : ↥(PermPaper4Barriers.Deep.partitions q D))
                                    (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) (v : V x)
                                    (hx : PermPaper4Barriers.Deep.Separated (H + 2 * n + 2) ↑x),
                                    (T b) ((PermPaper4Barriers.Deep.keptInclusion K V x hx) v) y ≠ 0 →
                                      ∀ (z : ℤ),
                                        q + 2 - n < PermPaper4Barriers.Deep.lengths (↑x) (↑y) z ∧
                                          H < PermPaper4Barriers.Deep.boxes (↑x) (↑y) z
```

</details>

<details>
<summary>PermPaper4Barriers.DeepOrbit · 31 条源码定理 · 60 个内核声明</summary>

[`PermPaper4Barriers.Deep.span_split`](PermPaper4Barriers/DeepOrbit.lean#L26)

```lean
PermPaper4Barriers.Deep.span_split :
∀ {K J : Type} [inst : Field K] {n : ℕ}, Submodule.span K (Set.range PermPaper4Barriers.Deep.splitForm) = ⊤
```

[`PermPaper4Barriers.Deep.column_hom`](PermPaper4Barriers/DeepOrbit.lean#L47)

```lean
PermPaper4Barriers.Deep.column_hom :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] (g : J × J → K) (j : J),
  (PermPaper4Barriers.Deep.column g j).IsHomogeneous 1
```

[`PermPaper4Barriers.Deep.act_apply`](PermPaper4Barriers/DeepOrbit.lean#L58)

```lean
PermPaper4Barriers.Deep.act_apply :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} (g : J × J → K)
  (F : PermPaper4Barriers.Deep.Piece J K n),
  ↑((PermPaper4Barriers.Deep.act g n) F) = (MvPolynomial.aeval (PermPaper4Barriers.Deep.column g)) ↑F
```

[`PermPaper4Barriers.Deep.act_id`](PermPaper4Barriers/DeepOrbit.lean#L61)

```lean
PermPaper4Barriers.Deep.act_id :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} [inst_2 : DecidableEq J]
  (F : PermPaper4Barriers.Deep.Piece J K n),
  (PermPaper4Barriers.Deep.act (fun p => if p.1 = p.2 then 1 else 0) n) F = F
```

[`PermPaper4Barriers.Deep.act_split`](PermPaper4Barriers/DeepOrbit.lean#L75)

```lean
PermPaper4Barriers.Deep.act_split :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} (g : J × J → K)
  (x : Fin n → PermPaper4Barriers.Deep.Piece J K 1),
  (PermPaper4Barriers.Deep.act g n) (PermPaper4Barriers.Deep.splitForm x) =
    PermPaper4Barriers.Deep.splitForm fun i => (PermPaper4Barriers.Deep.act g 1) (x i)
```

[`PermPaper4Barriers.Deep.span_point`](PermPaper4Barriers/DeepOrbit.lean#L87)

```lean
PermPaper4Barriers.Deep.span_point :
∀ {K J : Type} [inst : Field K] [Fintype J] {n : ℕ} [Infinite K],
  Submodule.span K (Set.range fun x => PermPaper4Barriers.Deep.point x n) = ⊤
```

[`PermPaper4Barriers.Deep.point_orbit`](PermPaper4Barriers/DeepOrbit.lean#L100)

```lean
PermPaper4Barriers.Deep.point_orbit :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} (x : J → K)
  (F : PermPaper4Barriers.Deep.Piece J K n),
  ∃ p,
    p.IsHomogeneous n ∧
      ∀ (g : J × J → K),
        (MvPolynomial.eval g) p = (PermPaper4Barriers.Deep.point x n) ((PermPaper4Barriers.Deep.act g n) F)
```

[`PermPaper4Barriers.Deep.polynomial_entry`](PermPaper4Barriers/DeepOrbit.lean#L118)

```lean
PermPaper4Barriers.Deep.polynomial_entry :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} [Infinite K]
  (F : PermPaper4Barriers.Deep.Piece J K n) (l : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] K),
  ∃ p,
    p.IsHomogeneous n ∧ ∀ (g : J × J → K), (MvPolynomial.eval g) p = l ((PermPaper4Barriers.Deep.act g n) F)
```

[`PermPaper4Barriers.Deep.orbit_hom`](PermPaper4Barriers/DeepOrbit.lean#L162)

```lean
PermPaper4Barriers.Deep.orbit_hom :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} [inst_2 : Infinite K]
  (M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K) (F : PermPaper4Barriers.Deep.Piece J K n)
  (b : B) (a : A), ((PermPaper4Barriers.Deep.orbit M) F b a).IsHomogeneous n
```

[`PermPaper4Barriers.Deep.orbit_eval`](PermPaper4Barriers/DeepOrbit.lean#L167)

```lean
PermPaper4Barriers.Deep.orbit_eval :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} [inst_2 : Infinite K]
  (M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K) (F : PermPaper4Barriers.Deep.Piece J K n)
  (g : J × J → K),
  ((PermPaper4Barriers.Deep.orbit M) F).map ⇑(MvPolynomial.eval g) = M ((PermPaper4Barriers.Deep.act g n) F)
```

[`PermPaper4Barriers.Deep.rank_le_productRank`](PermPaper4Barriers/DeepOrbit.lean#L178)

```lean
PermPaper4Barriers.Deep.rank_le_productRank :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype A] {n : ℕ}
  (M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K)
  (x : Fin n → PermPaper4Barriers.Deep.Piece J K 1),
  (M (PermPaper4Barriers.Deep.splitForm x)).rank ≤ PermPaper4Barriers.Deep.productRank M
```

[`PermPaper4Barriers.Deep.productRank_pos`](PermPaper4Barriers/DeepOrbit.lean#L186)

```lean
PermPaper4Barriers.Deep.productRank_pos :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype A] {n : ℕ}
  {M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K},
  M ≠ 0 → 0 < PermPaper4Barriers.Deep.productRank M
```

[`PermPaper4Barriers.Deep.orbit_pruning`](PermPaper4Barriers/DeepOrbit.lean#L211)

```lean
PermPaper4Barriers.Deep.orbit_pruning :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : Fintype A] [Fintype B] {n : ℕ}
  [inst_4 : Infinite K] (q H : ℕ),
  2 ≤ n →
    Fintype.card J = q + 2 →
      ∀ {M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K},
        M ≠ 0 →
          ∀ (P : PermPaper4Barriers.Deep.Piece J K n) {θ : ℝ},
            0 ≤ θ →
              θ < ↑(M P).rank / ↑(PermPaper4Barriers.Deep.productRank M) →
                ∀ᶠ (D : ℕ) in Filter.atTop,
                  ∀ (V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type)
                    [inst_5 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
                    [inst_6 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
                    [∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)), FiniteDimensional K (V x)]
                    (W : ↥(PermPaper4Barriers.Deep.partitions q (D + n)) → Type)
                    [inst_8 : (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → AddCommGroup (W y)]
                    [inst_9 : (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → _root_.Module K (W y)]
                    (e :
                      (A → PermPaper4Barriers.Deep.Piece (J × J) K D) ≃ₗ[K]
                        (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x)
                    (f :
                      (B → PermPaper4Barriers.Deep.Piece (J × J) K (D + n)) ≃ₗ[K]
                        (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → W y),
                    (∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)),
                        ↑(Module.finrank K (V x)) ≤ ↑(Fintype.card A) * PermPaper4Barriers.Deep.weyl ↑x ^ 2) →
                      (∀ (b : PermPaper4Barriers.Deep.Piece J K n)
                          (x : ↥(PermPaper4Barriers.Deep.partitions q D))
                          (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) (v : V x),
                          ((PermPaper4Barriers.Deep.inBlocks D (PermPaper4Barriers.Deep.orbit M) ⋯ e f) b)
                                (Pi.single x v) y ≠
                              0 →
                            ∀ (i : Fin (q + 2)), ↑y i ≤ ↑x i + n) →
                        have T :=
                          PermPaper4Barriers.Deep.prune
                            (PermPaper4Barriers.Deep.inBlocks D (PermPaper4Barriers.Deep.orbit M) ⋯ e f)
                            (PermPaper4Barriers.Deep.deletion K (H + 2 * n + 2) V);
                        0 < PermPaper4Barriers.Deep.splitMax T PermPaper4Barriers.Deep.splitForm ∧
                          θ < PermPaper4Barriers.Deep.quotient T PermPaper4Barriers.Deep.splitForm P ∧
                            ∀ (b : PermPaper4Barriers.Deep.Piece J K n)
                              (x : ↥(PermPaper4Barriers.Deep.partitions q D))
                              (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) (v : V x)
                              (hx : PermPaper4Barriers.Deep.Separated (H + 2 * n + 2) ↑x),
                              (T b) ((PermPaper4Barriers.Deep.keptInclusion K V x hx) v) y ≠ 0 →
                                ∀ (z : ℤ),
                                  q + 2 - n < PermPaper4Barriers.Deep.lengths (↑x) (↑y) z ∧
                                    H < PermPaper4Barriers.Deep.boxes (↑x) (↑y) z
```

[`PermPaper4Barriers.Deep.column_comp`](PermPaper4Barriers/DeepOrbit.lean#L246)

```lean
PermPaper4Barriers.Deep.column_comp :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] (g h : J × J → K) (j : J),
  (MvPolynomial.aeval (PermPaper4Barriers.Deep.column g)) (PermPaper4Barriers.Deep.column h j) =
    PermPaper4Barriers.Deep.column (PermPaper4Barriers.Deep.mm g h) j
```

[`PermPaper4Barriers.Deep.act_mul`](PermPaper4Barriers/DeepOrbit.lean#L255)

```lean
PermPaper4Barriers.Deep.act_mul :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} (g h : J × J → K)
  (F : PermPaper4Barriers.Deep.Piece J K n),
  (PermPaper4Barriers.Deep.act g n) ((PermPaper4Barriers.Deep.act h n) F) =
    (PermPaper4Barriers.Deep.act (PermPaper4Barriers.Deep.mm g h) n) F
```

[`PermPaper4Barriers.Deep.rightVar_hom`](PermPaper4Barriers/DeepOrbit.lean#L269)

```lean
PermPaper4Barriers.Deep.rightVar_hom :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] (h : J × J → K) (p : J × J),
  (PermPaper4Barriers.Deep.rightVar h p).IsHomogeneous 1
```

[`PermPaper4Barriers.Deep.translate_apply`](PermPaper4Barriers/DeepOrbit.lean#L282)

```lean
PermPaper4Barriers.Deep.translate_apply :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {D : ℕ} (h : J × J → K)
  (F : PermPaper4Barriers.Deep.Piece (J × J) K D),
  ↑((PermPaper4Barriers.Deep.translate h D) F) = (MvPolynomial.aeval (PermPaper4Barriers.Deep.rightVar h)) ↑F
```

[`PermPaper4Barriers.Deep.eval_right`](PermPaper4Barriers/DeepOrbit.lean#L286)

```lean
PermPaper4Barriers.Deep.eval_right :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] (g h : J × J → K) (p : MvPolynomial (J × J) K),
  (MvPolynomial.eval g) ((MvPolynomial.aeval (PermPaper4Barriers.Deep.rightVar h)) p) =
    (MvPolynomial.eval (PermPaper4Barriers.Deep.mm g h)) p
```

[`PermPaper4Barriers.Deep.orbit_covariant`](PermPaper4Barriers/DeepOrbit.lean#L297)

```lean
PermPaper4Barriers.Deep.orbit_covariant :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype J] {n : ℕ} [inst_2 : Infinite K]
  (M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K) (h : J × J → K)
  (F : PermPaper4Barriers.Deep.Piece J K n) (b : B) (a : A),
  (MvPolynomial.aeval (PermPaper4Barriers.Deep.rightVar h)) ((PermPaper4Barriers.Deep.orbit M) F b a) =
    (PermPaper4Barriers.Deep.orbit M) ((PermPaper4Barriers.Deep.act h n) F) b a
```

[`PermPaper4Barriers.Deep.amplify_equivariant`](PermPaper4Barriers/DeepOrbit.lean#L310)

```lean
PermPaper4Barriers.Deep.amplify_equivariant :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : Fintype A] {D n : ℕ} [inst_3 : Infinite K]
  (M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K) (h : J × J → K)
  (F : PermPaper4Barriers.Deep.Piece J K n) (v : A → PermPaper4Barriers.Deep.Piece (J × J) K D) (b : B),
  (PermPaper4Barriers.Deep.translate h (D + n))
      (((PermPaper4Barriers.Deep.amplifyFamily D (PermPaper4Barriers.Deep.orbit M) ⋯) F) v b) =
    ((PermPaper4Barriers.Deep.amplifyFamily D (PermPaper4Barriers.Deep.orbit M) ⋯)
        ((PermPaper4Barriers.Deep.act h n) F))
      (fun a => (PermPaper4Barriers.Deep.translate h D) (v a)) b
```

[`PermPaper4Barriers.Deep.mm_assoc`](PermPaper4Barriers/DeepOrbit.lean#L324)

```lean
PermPaper4Barriers.Deep.mm_assoc :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] (g h k : J × J → K),
  PermPaper4Barriers.Deep.mm (PermPaper4Barriers.Deep.mm g h) k =
    PermPaper4Barriers.Deep.mm g (PermPaper4Barriers.Deep.mm h k)
```

[`PermPaper4Barriers.Deep.translate_mul`](PermPaper4Barriers/DeepOrbit.lean#L329)

```lean
PermPaper4Barriers.Deep.translate_mul :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {D : ℕ} [Infinite K] (g h : J × J → K)
  (p : PermPaper4Barriers.Deep.Piece (J × J) K D),
  (PermPaper4Barriers.Deep.translate g D) ((PermPaper4Barriers.Deep.translate h D) p) =
    (PermPaper4Barriers.Deep.translate (PermPaper4Barriers.Deep.mm g h) D) p
```

[`PermPaper4Barriers.Deep.translate_id`](PermPaper4Barriers/DeepOrbit.lean#L336)

```lean
PermPaper4Barriers.Deep.translate_id :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {D : ℕ} [Infinite K] [inst_3 : DecidableEq J]
  (p : PermPaper4Barriers.Deep.Piece (J × J) K D),
  (PermPaper4Barriers.Deep.translate (fun ij => if ij.1 = ij.2 then 1 else 0) D) p = p
```

[`PermPaper4Barriers.Deep.translate_entry`](PermPaper4Barriers/DeepOrbit.lean#L348)

```lean
PermPaper4Barriers.Deep.translate_entry :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] {D : ℕ} [Infinite K]
  (p : PermPaper4Barriers.Deep.Piece (J × J) K D) (l : PermPaper4Barriers.Deep.Piece (J × J) K D →ₗ[K] K),
  ∃ q,
    q.IsHomogeneous D ∧
      ∀ (h : J × J → K), (MvPolynomial.eval h) q = l ((PermPaper4Barriers.Deep.translate h D) p)
```

[`PermPaper4Barriers.Deep.inherited`](PermPaper4Barriers/DeepOrbit.lean#L392)

```lean
PermPaper4Barriers.Deep.inherited :
∀ {K J A : Type} [inst : Field K] [inst_1 : Fintype J] [Fintype A] {D : ℕ} [Infinite K] {E : Type}
  [inst_4 : AddCommGroup E] [inst_5 : _root_.Module K E] [inst_6 : DecidableEq J]
  (ρ : (J × J → K) → E →ₗ[K] E) (e : E →ₗ[K] A → PermPaper4Barriers.Deep.Piece (J × J) K D),
  Function.Injective ⇑e →
    (∀ (g : J × J → K) (v : E) (i : A), e ((ρ g) v) i = (PermPaper4Barriers.Deep.translate g D) (e v i)) →
      PermPaper4Barriers.Deep.PolyRep ρ D
```

[`PermPaper4Barriers.Deep.relabel_apply`](PermPaper4Barriers/DeepOrbit.lean#L424)

```lean
PermPaper4Barriers.Deep.relabel_apply :
∀ {K J A : Type} [inst : Field K] [inst_1 : Fintype J] {D : ℕ} {E : Type} [inst_2 : AddCommGroup E]
  [inst_3 : _root_.Module K E] (e : (A → PermPaper4Barriers.Deep.Piece (J × J) K D) ≃ₗ[K] E) (h : J × J → K)
  (v : E),
  (PermPaper4Barriers.Deep.relabel e h) v = e fun i => (PermPaper4Barriers.Deep.translate h D) (e.symm v i)
```

[`PermPaper4Barriers.Deep.relabel_poly`](PermPaper4Barriers/DeepOrbit.lean#L427)

```lean
PermPaper4Barriers.Deep.relabel_poly :
∀ {K J A : Type} [inst : Field K] [inst_1 : Fintype J] [Fintype A] {D : ℕ} [Infinite K] {E : Type}
  [inst_4 : AddCommGroup E] [inst_5 : _root_.Module K E] [inst_6 : DecidableEq J]
  (e : (A → PermPaper4Barriers.Deep.Piece (J × J) K D) ≃ₗ[K] E),
  PermPaper4Barriers.Deep.PolyRep (PermPaper4Barriers.Deep.relabel e) D
```

[`PermPaper4Barriers.Deep.restricted_poly`](PermPaper4Barriers/DeepOrbit.lean#L440)

```lean
PermPaper4Barriers.Deep.restricted_poly :
∀ {K J A : Type} [inst : Field K] [inst_1 : Fintype J] [Fintype A] {D : ℕ} [Infinite K] {E : Type}
  [inst_4 : AddCommGroup E] [inst_5 : _root_.Module K E] {G : Type} [inst_6 : AddCommGroup G]
  [inst_7 : _root_.Module K G] [inst_8 : DecidableEq J]
  (e : (A → PermPaper4Barriers.Deep.Piece (J × J) K D) ≃ₗ[K] E) (test : E →ₗ[K] G)
  (hs : ∀ (g : J × J → K), ∀ x ∈ test.ker, (PermPaper4Barriers.Deep.relabel e g) x ∈ test.ker),
  PermPaper4Barriers.Deep.PolyRep (PermPaper4Barriers.Deep.restricted e test hs) D
```

[`PermPaper4Barriers.Deep.relabel_stable`](PermPaper4Barriers/DeepOrbit.lean#L451)

```lean
PermPaper4Barriers.Deep.relabel_stable :
∀ {K J A : Type} [inst : Field K] [inst_1 : Fintype J] {D q L : ℕ}
  {V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type}
  [inst_2 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
  [inst_3 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
  (e :
    (A → PermPaper4Barriers.Deep.Piece (J × J) K D) ≃ₗ[K]
      (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x),
  (∀ (g : J × J → K) (x y : ↥(PermPaper4Barriers.Deep.partitions q D)) (v : V x),
      x ≠ y → (PermPaper4Barriers.Deep.relabel e g) (Pi.single x v) y = 0) →
    ∀ (g : J × J → K),
      ∀ a ∈ (PermPaper4Barriers.Deep.deletion K L V).ker,
        (PermPaper4Barriers.Deep.relabel e g) a ∈ (PermPaper4Barriers.Deep.deletion K L V).ker
```

[`PermPaper4Barriers.Deep.inBlocks_apply`](PermPaper4Barriers/DeepOrbit.lean#L473)

```lean
PermPaper4Barriers.Deep.inBlocks_apply :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : Fintype A] {D n : ℕ} [inst_3 : Infinite K]
  {E T : Type} [inst_4 : AddCommGroup E] [inst_5 : _root_.Module K E] [inst_6 : AddCommGroup T]
  [inst_7 : _root_.Module K T] (M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K)
  (e : (A → PermPaper4Barriers.Deep.Piece (J × J) K D) ≃ₗ[K] E)
  (f : (B → PermPaper4Barriers.Deep.Piece (J × J) K (D + n)) ≃ₗ[K] T)
  (F : PermPaper4Barriers.Deep.Piece J K n) (v : E),
  ((PermPaper4Barriers.Deep.inBlocks D (PermPaper4Barriers.Deep.orbit M) ⋯ e f) F) v =
    f (((PermPaper4Barriers.Deep.amplifyFamily D (PermPaper4Barriers.Deep.orbit M) ⋯) F) (e.symm v))
```

[`PermPaper4Barriers.Deep.pruned_equivariant`](PermPaper4Barriers/DeepOrbit.lean#L481)

```lean
PermPaper4Barriers.Deep.pruned_equivariant :
∀ {K J A B : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : Fintype A] {D n : ℕ} [inst_3 : Infinite K]
  {E T : Type} [inst_4 : AddCommGroup E] [inst_5 : _root_.Module K E] [inst_6 : AddCommGroup T]
  [inst_7 : _root_.Module K T] {G : Type} [inst_8 : AddCommGroup G] [inst_9 : _root_.Module K G]
  (M : PermPaper4Barriers.Deep.Piece J K n →ₗ[K] Matrix B A K)
  (e : (A → PermPaper4Barriers.Deep.Piece (J × J) K D) ≃ₗ[K] E)
  (f : (B → PermPaper4Barriers.Deep.Piece (J × J) K (D + n)) ≃ₗ[K] T) (test : E →ₗ[K] G)
  (hs : ∀ (g : J × J → K), ∀ x ∈ test.ker, (PermPaper4Barriers.Deep.relabel e g) x ∈ test.ker) (g : J × J → K)
  (F : PermPaper4Barriers.Deep.Piece J K n) (v : ↥test.ker),
  have L :=
    PermPaper4Barriers.Deep.prune (PermPaper4Barriers.Deep.inBlocks D (PermPaper4Barriers.Deep.orbit M) ⋯ e f)
      test;
  (PermPaper4Barriers.Deep.relabel f g) ((L F) v) =
    (L ((PermPaper4Barriers.Deep.act g n) F)) ((PermPaper4Barriers.Deep.restricted e test hs g) v)
```

</details>

<details>
<summary>PermPaper4Barriers.DeepPieri · 9 条源码定理 · 41 个内核声明</summary>

[`PermPaper4Barriers.Deep.select`](PermPaper4Barriers/DeepPieri.lean#L19)

```lean
PermPaper4Barriers.Deep.select :
∀ {K E T : Type} [inst : Field K] [inst_1 : AddCommGroup E] [inst_2 : _root_.Module K E]
  [inst_3 : AddCommGroup T] [inst_4 : _root_.Module K T] {s : Set E},
  Submodule.span K s = ⊤ → ∀ (f : E →ₗ[K] T) {v : E}, f v ≠ 0 → ∃ w ∈ s, f w ≠ 0
```

[`PermPaper4Barriers.Deep.distinct_weights`](PermPaper4Barriers/DeepPieri.lean#L26)

```lean
PermPaper4Barriers.Deep.distinct_weights :
∀ {K E : Type} [inst : Field K] [CharZero K] [inst_2 : AddCommGroup E] [inst_3 : _root_.Module K E] {i j : ℕ}
  {v : E}, v ≠ 0 → 2 ^ i • v = 2 ^ j • v → i = j
```

[`PermPaper4Barriers.Deep.partial_sums`](PermPaper4Barriers/DeepPieri.lean#L46)

```lean
PermPaper4Barriers.Deep.partial_sums :
∀ {K E T U G : Type} [inst : Field K] [CharZero K] [inst_2 : AddCommGroup E] [inst_3 : _root_.Module K E]
  [inst_4 : AddCommGroup T] [inst_5 : _root_.Module K T] [inst_6 : AddCommGroup U]
  [inst_7 : _root_.Module K U] {n : ℕ} {ρ : G → E →ₗ[K] E} {σ : G → T →ₗ[K] T} {τ : G → U →ₗ[K] U} {s : G}
  {r t : ℕ},
  PermPaper4Barriers.Deep.WeightData ρ τ s r →
    PermPaper4Barriers.Deep.WeightData σ τ s t →
      PermPaper4Barriers.Deep.BoundedWeights (τ s) n →
        ∀ (M : U →ₗ[K] E →ₗ[K] T),
          (∀ (g : G) (b : U) (v : E), (σ g) ((M b) v) = (M ((τ g) b)) ((ρ g) v)) →
            ∀ {b : U} {v : E}, (M b) v ≠ 0 → r ≤ t ∧ t ≤ r + n
```

[`PermPaper4Barriers.Deep.column_dilation`](PermPaper4Barriers/DeepPieri.lean#L78)

```lean
PermPaper4Barriers.Deep.column_dilation :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] (S : Finset J) (j : J),
  PermPaper4Barriers.Deep.column (PermPaper4Barriers.Deep.dilation K S) j =
    (2 ^ if j ∈ S then 1 else 0) • MvPolynomial.X j
```

[`PermPaper4Barriers.Deep.act_bounded`](PermPaper4Barriers/DeepPieri.lean#L90)

```lean
PermPaper4Barriers.Deep.act_bounded :
∀ {K J : Type} [inst : Field K] [inst_1 : Fintype J] [inst_2 : DecidableEq J] (S : Finset J) (n : ℕ),
  PermPaper4Barriers.Deep.BoundedWeights
    (PermPaper4Barriers.Deep.act (PermPaper4Barriers.Deep.dilation K S) n) n
```

[`PermPaper4Barriers.Deep.CauchyWeights.single`](PermPaper4Barriers/DeepPieri.lean#L143)

```lean
PermPaper4Barriers.Deep.CauchyWeights.single :
∀ {K A : Type} [inst : Field K] {D n q : ℕ} {V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type}
  [inst_1 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
  [inst_2 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
  {e :
    (A →
        PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q) K
          D) ≃ₗ[K]
      (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x},
  PermPaper4Barriers.Deep.CauchyWeights e n →
    ∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D))
      (g : PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q → K) (v : V x),
      (PermPaper4Barriers.Deep.relabel e g) (Pi.single x v) =
        Pi.single x ((PermPaper4Barriers.Deep.component e x g) v)
```

[`PermPaper4Barriers.Deep.CauchyWeights.proj`](PermPaper4Barriers/DeepPieri.lean#L155)

```lean
PermPaper4Barriers.Deep.CauchyWeights.proj :
∀ {K A : Type} [inst : Field K] {D n q : ℕ} {V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type}
  [inst_1 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
  [inst_2 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
  {e :
    (A →
        PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q) K
          D) ≃ₗ[K]
      (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x},
  PermPaper4Barriers.Deep.CauchyWeights e n →
    ∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D))
      (g : PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q → K)
      (v : (y : ↥(PermPaper4Barriers.Deep.partitions q D)) → V y),
      (PermPaper4Barriers.Deep.relabel e g) v x = (PermPaper4Barriers.Deep.component e x g) (v x)
```

[`PermPaper4Barriers.Deep.increment`](PermPaper4Barriers/DeepPieri.lean#L172)

```lean
PermPaper4Barriers.Deep.increment :
∀ {K A B : Type} [inst : Field K] [inst_1 : CharZero K] {D n q : ℕ}
  {V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type}
  [inst_2 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
  [inst_3 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
  {W : ↥(PermPaper4Barriers.Deep.partitions q (D + n)) → Type}
  [inst_4 : (x : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → AddCommGroup (W x)]
  [inst_5 : (x : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → _root_.Module K (W x)]
  [inst_6 : Fintype A]
  {e :
    (A →
        PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q) K
          D) ≃ₗ[K]
      (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x}
  {f :
    (B →
        PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q) K
          (D + n)) ≃ₗ[K]
      (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → W y},
  PermPaper4Barriers.Deep.CauchyWeights e n →
    PermPaper4Barriers.Deep.CauchyWeights f n →
      ∀ (M : PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q) K n →ₗ[K] Matrix B A K)
        (F : PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q) K n)
        (x : ↥(PermPaper4Barriers.Deep.partitions q D)) (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n)))
        (v : V x),
        ((PermPaper4Barriers.Deep.inBlocks D (PermPaper4Barriers.Deep.orbit M) ⋯ e f) F) (Pi.single x v) y ≠
            0 →
          ∀ (i : PermPaper4Barriers.Deep.Coord q), ↑y i ≤ ↑x i + n
```

[`PermPaper4Barriers.Deep.cauchy_pruning`](PermPaper4Barriers/DeepPieri.lean#L206)

```lean
PermPaper4Barriers.Deep.cauchy_pruning :
∀ {K A B : Type} [inst : Field K] [inst_1 : CharZero K] {n : ℕ} [inst_2 : Fintype A] [Fintype B] (q H : ℕ),
  2 ≤ n →
    ∀ {M : PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q) K n →ₗ[K] Matrix B A K},
      M ≠ 0 →
        ∀ (P : PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q) K n) {θ : ℝ},
          0 ≤ θ →
            θ < ↑(M P).rank / ↑(PermPaper4Barriers.Deep.productRank M) →
              ∀ᶠ (D : ℕ) in Filter.atTop,
                ∀ (V : ↥(PermPaper4Barriers.Deep.partitions q D) → Type)
                  [inst_4 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → AddCommGroup (V x)]
                  [inst_5 : (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → _root_.Module K (V x)]
                  [∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)), FiniteDimensional K (V x)]
                  (W : ↥(PermPaper4Barriers.Deep.partitions q (D + n)) → Type)
                  [inst_7 : (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → AddCommGroup (W y)]
                  [inst_8 : (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → _root_.Module K (W y)]
                  (e :
                    (A →
                        PermPaper4Barriers.Deep.Piece
                          (PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q) K D) ≃ₗ[K]
                      (x : ↥(PermPaper4Barriers.Deep.partitions q D)) → V x)
                  (f :
                    (B →
                        PermPaper4Barriers.Deep.Piece
                          (PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q) K (D + n)) ≃ₗ[K]
                      (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) → W y),
                  (∀ (x : ↥(PermPaper4Barriers.Deep.partitions q D)),
                      ↑(Module.finrank K (V x)) ≤ ↑(Fintype.card A) * PermPaper4Barriers.Deep.weyl ↑x ^ 2) →
                    ∀ (he : PermPaper4Barriers.Deep.CauchyWeights e n),
                      PermPaper4Barriers.Deep.CauchyWeights f n →
                        let test := PermPaper4Barriers.Deep.deletion K (H + 2 * n + 2) V;
                        have T :=
                          PermPaper4Barriers.Deep.prune
                            (PermPaper4Barriers.Deep.inBlocks D (PermPaper4Barriers.Deep.orbit M) ⋯ e f) test;
                        have ρ := PermPaper4Barriers.Deep.restricted e test ⋯;
                        have σ := PermPaper4Barriers.Deep.relabel f;
                        PermPaper4Barriers.Deep.PolyRep ρ D ∧
                          PermPaper4Barriers.Deep.PolyRep σ (D + n) ∧
                            (∀ (g : PermPaper4Barriers.Deep.Coord q × PermPaper4Barriers.Deep.Coord q → K)
                                (F : PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q) K n)
                                (v : ↥test.ker),
                                (σ g) ((T F) v) = (T ((PermPaper4Barriers.Deep.act g n) F)) ((ρ g) v)) ∧
                              0 < PermPaper4Barriers.Deep.splitMax T PermPaper4Barriers.Deep.splitForm ∧
                                θ < PermPaper4Barriers.Deep.quotient T PermPaper4Barriers.Deep.splitForm P ∧
                                  ∀ (b : PermPaper4Barriers.Deep.Piece (PermPaper4Barriers.Deep.Coord q) K n)
                                    (x : ↥(PermPaper4Barriers.Deep.partitions q D))
                                    (y : ↥(PermPaper4Barriers.Deep.partitions q (D + n))) (v : V x)
                                    (hx : PermPaper4Barriers.Deep.Separated (H + 2 * n + 2) ↑x),
                                    (T b) ((PermPaper4Barriers.Deep.keptInclusion K V x hx) v) y ≠ 0 →
                                      ∀ (z : ℤ),
                                        q + 2 - n < PermPaper4Barriers.Deep.lengths (↑x) (↑y) z ∧
                                          H < PermPaper4Barriers.Deep.boxes (↑x) (↑y) z
```

</details>


### 引理 4.1　极化、归纳与三次忠实性

<details>
<summary>PermPaper4Barriers.CubicFaithfulness · 11 条源码定理 · 30 个内核声明</summary>

[`PermPaper4Barriers.Cubic.linear_repr`](PermPaper4Barriers/CubicFaithfulness.lean#L13)

```lean
PermPaper4Barriers.Cubic.linear_repr :
∀ {I K : Type} [inst : Field K] [inst_1 : Fintype I],
  ∀ p ∈ MvPolynomial.homogeneousSubmodule I K 1, ∃ v, PermPaper4Barriers.Grad.linear v = p
```

[`PermPaper4Barriers.Cubic.as_linear`](PermPaper4Barriers/CubicFaithfulness.lean#L46)

```lean
PermPaper4Barriers.Cubic.as_linear :
∀ {σ K R : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R] [Fintype σ]
  (L : R →ₗ[K] σ → K),
  ∀ p ∈ MvPolynomial.homogeneousSubmodule σ K 1, ∃ u, ∀ (x : R), (MvPolynomial.eval (L x)) p = u x
```

[`PermPaper4Barriers.Cubic.rep_add`](PermPaper4Barriers/CubicFaithfulness.lean#L58)

```lean
PermPaper4Barriers.Cubic.rep_add :
∀ {σ K R : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R] (L : R →ₗ[K] σ → K)
  {p q : MvPolynomial σ K},
  PermPaper4Barriers.Cubic.represented L p →
    PermPaper4Barriers.Cubic.represented L q → PermPaper4Barriers.Cubic.represented L (p + q)
```

[`PermPaper4Barriers.Cubic.represent`](PermPaper4Barriers/CubicFaithfulness.lean#L64)

```lean
PermPaper4Barriers.Cubic.represent :
∀ {σ K R : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R] [Fintype σ] (L : R →ₗ[K] σ → K)
  (p : MvPolynomial σ K), p.IsHomogeneous 3 → PermPaper4Barriers.Cubic.represented L p
```

[`PermPaper4Barriers.Cubic.project_val`](PermPaper4Barriers/CubicFaithfulness.lean#L83)

```lean
PermPaper4Barriers.Cubic.project_val :
∀ {I K : Type} [inst : Field K] {n : ℕ} (p : PermPaper4Barriers.Grad.Forms I K n),
  (PermPaper4Barriers.Cubic.project n) ↑p = p
```

[`PermPaper4Barriers.Cubic.split_cubic`](PermPaper4Barriers/CubicFaithfulness.lean#L86)

```lean
PermPaper4Barriers.Cubic.split_cubic :
∀ {I σ K : Type} [inst : Field K] [Fintype σ] [CharZero K] [inst_3 : Fintype I] {n : ℕ},
  3 ≤ n →
    ∀ (e : PermPaper4Barriers.Grad.Forms I K n →ₗ[K] σ → K),
      Function.Surjective ⇑e →
        ∀ (f : MvPolynomial σ K),
          f.IsHomogeneous 3 →
            (∀ (z : Fin n × I → K), (MvPolynomial.eval (e (PermPaper4Barriers.Grad.splitForm z))) f = 0) →
              f = 0
```

[`PermPaper4Barriers.Cubic.split_faithful`](PermPaper4Barriers/CubicFaithfulness.lean#L109)

```lean
PermPaper4Barriers.Cubic.split_faithful :
∀ {I σ K : Type} [inst : Field K] [Fintype σ] [CharZero K] [inst_3 : Fintype I] {n : ℕ},
  3 ≤ n →
    ∀ (e : PermPaper4Barriers.Grad.Forms I K n →ₗ[K] σ → K),
      Function.Surjective ⇑e →
        PermPaper4Barriers.Grad.Faithful 3 (Set.range fun z => e (PermPaper4Barriers.Grad.splitForm z))
```

[`PermPaper4Barriers.Cubic.cubic_faithful`](PermPaper4Barriers/CubicFaithfulness.lean#L128)

```lean
PermPaper4Barriers.Cubic.cubic_faithful :
∀ {I σ K : Type} [inst : Field K] [Fintype σ] [CharZero K] [inst_3 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  3 ≤ n → PermPaper4Barriers.Grad.Faithful 3 (Set.range (PermPaper4Barriers.Grad.node e))
```

[`PermPaper4Barriers.Cubic.cubic_secant`](PermPaper4Barriers/CubicFaithfulness.lean#L132)

```lean
PermPaper4Barriers.Cubic.cubic_secant :
∀ {I σ K : Type} [inst : Field K] [Fintype σ] [CharZero K] [inst_3 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  3 ≤ n →
    ∀ (m : ℕ),
      PermPaper4Barriers.Grad.Faithful (3 * m)
        (PermPaper4Barriers.Grad.secantCone (Fin m) (Set.range (PermPaper4Barriers.Grad.node e)))
```

[`PermPaper4Barriers.Cubic.cubic_gradient`](PermPaper4Barriers/CubicFaithfulness.lean#L138)

```lean
PermPaper4Barriers.Cubic.cubic_gradient :
∀ {I σ K : Type} [inst : Field K] [inst_1 : Fintype σ] [inst_2 : CharZero K] [inst_3 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) {ι : Type} [inst_4 : Fintype ι]
  [inst_5 : DecidableEq ι],
  3 ≤ n →
    ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (Q : σ → MvPolynomial (ι × σ) K)
      (g : MvPolynomial (ι × Fin n × I) K),
      g ≠ 0 →
        (∀ (u : ι × Fin n × I → K),
            (MvPolynomial.eval u) g ≠ 0 →
              (MvPolynomial.eval fun ij => (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
                  (∑ j, Q j * PermPaper4Barriers.Grad.residual ι ((PermPaper4Barriers.Grad.coords e) P) j) =
                1) →
          (∀ (a : ι →₀ ℕ),
              (∀ (i : ι), a i ≤ 3) →
                ∑ j,
                      (MvPolynomial.eval fun ij => (PermPaper4Barriers.Grad.coords e) P ij.2)
                          (PermPaper4Barriers.Grad.block (Q j) a) *
                        (PermPaper4Barriers.Grad.coords e) P j =
                    -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
                  ∃ j, PermPaper4Barriers.Grad.block (Q j) a ≠ 0) ∧
            (PermPaper4Barriers.Grad.boxIndex 3 fun x => ⟨3, ⋯⟩) ∈ PermPaper4Barriers.Grad.supportSet Q ∧
              4 ^ Fintype.card ι ≤ (PermPaper4Barriers.Grad.supportSet Q).card ∧
                3 * Fintype.card ι ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

[`PermPaper4Barriers.Cubic.cubic_nonlinear`](PermPaper4Barriers/CubicFaithfulness.lean#L151)

```lean
PermPaper4Barriers.Cubic.cubic_nonlinear :
∀ {I σ K : Type} [inst : Field K] [inst_1 : Fintype σ] [inst_2 : CharZero K] [inst_3 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) {ι : Type} [inst_4 : Fintype ι]
  [DecidableEq ι] {τ : Type} [inst_6 : Fintype τ],
  3 ≤ n →
    ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ) (d : τ → ℕ)
      (l : (t : τ) → Fin (d t + 1) → σ → K),
      (∀ (t : τ) (x : ι → σ → K),
          ∃ c, (PermPaper4Barriers.Grad.expand x) (H t) = (MvPolynomial.monomial (a t)) c) →
        (∀ (t : τ), d t + 1 + ∑ i, Min.min ((a t) i) 3 ≤ 3 * Fintype.card ι) →
          ∀ (g : MvPolynomial (ι × Fin n × I) K),
            g ≠ 0 →
              ¬∀ (u : ι × Fin n × I → K),
                  (MvPolynomial.eval u) g ≠ 0 →
                    (MvPolynomial.eval fun ij =>
                          (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
                        (∑ t,
                          H t *
                            ∏ j,
                              PermPaper4Barriers.Grad.residualRead ι ((PermPaper4Barriers.Grad.coords e) P)
                                (l t j)) =
                      1
```

</details>

<details>
<summary>PermPaper4Barriers.CubicInduction · 3 条源码定理 · 10 个内核声明</summary>

[`PermPaper4Barriers.Cubic.cubes`](PermPaper4Barriers/CubicInduction.lean#L14)

```lean
PermPaper4Barriers.Cubic.cubes :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R] (V : Submodule K R) [CharZero K]
  {m : ℕ} (F : R → K),
  (∀ (u v : R), F (u + v) = F u + F v) →
    (∀ x ∈ V, ∀ a ∈ V ^ m, F (x ^ 3 * a) = 0) → ∀ p ∈ V ^ (m + 3), F p = 0
```

[`PermPaper4Barriers.Cubic.extend_cubes`](PermPaper4Barriers/CubicInduction.lean#L39)

```lean
PermPaper4Barriers.Cubic.extend_cubes :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (V : Submodule K R) [CharZero K] {m : ℕ},
  (∀ x ∈ V,
      ∀ y ∈ V, ∀ z ∈ V, ∀ a ∈ V ^ m, ∀ b ∈ V ^ m, ∀ c ∈ V ^ m, T.f (x ^ 3 * a) (y ^ 3 * b) (z ^ 3 * c) = 0) →
    ∀ p ∈ V ^ (m + 3), ∀ q ∈ V ^ (m + 3), ∀ r ∈ V ^ (m + 3), T.f p q r = 0
```

[`PermPaper4Barriers.Cubic.all_products`](PermPaper4Barriers/CubicInduction.lean#L59)

```lean
PermPaper4Barriers.Cubic.all_products :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (V : Submodule K R) [CharZero K] {n : ℕ},
  3 ≤ n →
    (∀ (w : Fin n → R), (∀ (i : Fin n), w i ∈ V) → T.f (∏ i, w i) (∏ i, w i) (∏ i, w i) = 0) →
      ∀ p ∈ V ^ n, ∀ q ∈ V ^ n, ∀ r ∈ V ^ n, T.f p q r = 0
```

</details>

<details>
<summary>PermPaper4Barriers.CubicPolar · 8 条源码定理 · 35 个内核声明</summary>

[`PermPaper4Barriers.Cubic.Tri.add₂`](PermPaper4Barriers/CubicPolar.lean#L20)

```lean
PermPaper4Barriers.Cubic.Tri.add₂ :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (a b c d : R), T.f a (b + c) d = T.f a b d + T.f a c d
```

[`PermPaper4Barriers.Cubic.Tri.add₃`](PermPaper4Barriers/CubicPolar.lean#L23)

```lean
PermPaper4Barriers.Cubic.Tri.add₃ :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (a b c d : R), T.f a b (c + d) = T.f a b c + T.f a b d
```

[`PermPaper4Barriers.Cubic.polar`](PermPaper4Barriers/CubicPolar.lean#L30)

```lean
PermPaper4Barriers.Cubic.polar :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R] (V : Submodule K R)
  (F : R → R → R → K),
  (∀ (a b c d : R), F (a + b) c d = F a c d + F b c d) →
    (∀ (a b c d : R), F a (b + c) d = F a b d + F a c d) →
      (∀ (a b c d : R), F a b (c + d) = F a b c + F a b d) →
        (∀ a ∈ V, F a a a = 0) →
          ∀ (x y z : R), x ∈ V → y ∈ V → z ∈ V → PermPaper4Barriers.Cubic.sym F x y z = 0
```

[`PermPaper4Barriers.Cubic.shared`](PermPaper4Barriers/CubicPolar.lean#L47)

```lean
PermPaper4Barriers.Cubic.shared :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (V : Submodule K R) (a b c : R),
  (∀ u ∈ V, T.f (u * a) (u * b) (u * c) = 0) →
    ∀ (x y z : R), x ∈ V → y ∈ V → z ∈ V → PermPaper4Barriers.Cubic.six T a b c x y z = 0
```

[`PermPaper4Barriers.Cubic.first_slot`](PermPaper4Barriers/CubicPolar.lean#L56)

```lean
PermPaper4Barriers.Cubic.first_slot :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (V : Submodule K R) [CharZero K] (a : R),
  (∀ u ∈ V, T.f (u * a) (u * a) (u * a) = 0) →
    ∀ (x y z : R), x ∈ V → y ∈ V → z ∈ V → T.f (x * a) (y * a) (z * a) = 0
```

[`PermPaper4Barriers.Cubic.base_relation`](PermPaper4Barriers/CubicPolar.lean#L68)

```lean
PermPaper4Barriers.Cubic.base_relation :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (V : Submodule K R) [CharZero K],
  (∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, T.f (u * v * w) (u * v * w) (u * v * w) = 0) →
    ∀ (a b c d e f x y z : R),
      a ∈ V →
        b ∈ V →
          c ∈ V →
            d ∈ V →
              e ∈ V → f ∈ V → x ∈ V → y ∈ V → z ∈ V → PermPaper4Barriers.Cubic.full T a b c d e f x y z = 0
```

[`PermPaper4Barriers.Cubic.base`](PermPaper4Barriers/CubicPolar.lean#L88)

```lean
PermPaper4Barriers.Cubic.base :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (V : Submodule K R) [CharZero K],
  (∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, T.f (u * v * w) (u * v * w) (u * v * w) = 0) →
    ∀ (x y z : R), x ∈ V → y ∈ V → z ∈ V → T.f (x ^ 3) (y ^ 3) (z ^ 3) = 0
```

[`PermPaper4Barriers.Cubic.raise_degree`](PermPaper4Barriers/CubicPolar.lean#L109)

```lean
PermPaper4Barriers.Cubic.raise_degree :
∀ {R K : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R]
  (T : PermPaper4Barriers.Cubic.Tri K R) (V : Submodule K R) [CharZero K] {m : ℕ},
  (∀ (a b c : R),
      a ∈ V ^ (m + 2) → b ∈ V ^ (m + 2) → c ∈ V ^ (m + 2) → ∀ u ∈ V, T.f (u * a) (u * b) (u * c) = 0) →
    ∀ (x y z A B C : R),
      x ∈ V → y ∈ V → z ∈ V → A ∈ V ^ m → B ∈ V ^ m → C ∈ V ^ m → T.f (x ^ 3 * A) (y ^ 3 * B) (z ^ 3 * C) = 0
```

</details>


### 定理 5 与 Example 1　梯度、割线锥和尖锐性

<details>
<summary>PermPaper4Barriers.GradDivide · 3 条源码定理 · 7 个内核声明</summary>

[`PermPaper4Barriers.Grad.divided_monomial`](PermPaper4Barriers/GradDivide.lean#L16)

```lean
PermPaper4Barriers.Grad.divided_monomial :
∀ {K σ : Type} [inst : Field K] [inst_1 : Fintype σ] (P : σ → K) (a : σ →₀ ℕ) (c : K),
  PermPaper4Barriers.Grad.Divided P ((MvPolynomial.monomial a) c) (Finsupp.degree a - 1)
```

[`PermPaper4Barriers.Grad.divided_homogeneous`](PermPaper4Barriers/GradDivide.lean#L47)

```lean
PermPaper4Barriers.Grad.divided_homogeneous :
∀ {K σ : Type} [inst : Field K] [inst_1 : Fintype σ] (P : σ → K) {d : ℕ} {f : MvPolynomial σ K},
  f.IsHomogeneous d → PermPaper4Barriers.Grad.Divided P f (d - 1)
```

[`PermPaper4Barriers.Grad.quartic_multiplier`](PermPaper4Barriers/GradDivide.lean#L65)

```lean
PermPaper4Barriers.Grad.quartic_multiplier :
∀ {K σ : Type} [inst : Field K] [inst_1 : Fintype σ] [CharZero K] (P : σ → K) {f : MvPolynomial σ K},
  f.IsHomogeneous 4 →
    (MvPolynomial.eval P) f ≠ 0 →
      ∃ Q,
        (∀ (x : σ → K),
            (MvPolynomial.eval fun ij => x ij.2) (∑ j, Q j * PermPaper4Barriers.Grad.residual Unit P j) =
              ((MvPolynomial.eval x) f - (MvPolynomial.eval P) f) / -(MvPolynomial.eval P) f) ∧
          (∀ i < 4, (PermPaper4Barriers.Grad.paired P Q).coeff (Finsupp.single () i) = -1) ∧
            (Finset.univ.sup fun j => (Q j).totalDegree) = 3
```

</details>

<details>
<summary>PermPaper4Barriers.GradExample · 12 条源码定理 · 25 个内核声明</summary>

[`PermPaper4Barriers.Grad.Sharp.read_degree`](PermPaper4Barriers/GradExample.lean#L12)

```lean
PermPaper4Barriers.Grad.Sharp.read_degree :
∀ {K σ : Type} [inst : Field K] (u : K) (F : PermPaper4Barriers.Grad.Sharp.Ternary K → MvPolynomial σ K)
  {d : ℕ},
  (∀ (x : PermPaper4Barriers.Grad.Sharp.Ternary K), (F x).IsHomogeneous d) →
    ∀ (i : Fin 3), (PermPaper4Barriers.Grad.Sharp.read (MvPolynomial.C u) F i).IsHomogeneous d
```

[`PermPaper4Barriers.Grad.Sharp.hdet_degree`](PermPaper4Barriers/GradExample.lean#L17)

```lean
PermPaper4Barriers.Grad.Sharp.hdet_degree :
∀ {K σ : Type} [inst : Field K] (F : PermPaper4Barriers.Grad.Sharp.Ternary K → MvPolynomial σ K),
  (∀ (x : PermPaper4Barriers.Grad.Sharp.Ternary K), (F x).IsHomogeneous 1) →
    ∀ (x : PermPaper4Barriers.Grad.Sharp.Ternary K), (PermPaper4Barriers.Grad.Sharp.hdet F x).IsHomogeneous 3
```

[`PermPaper4Barriers.Grad.Sharp.minor_degree`](PermPaper4Barriers/GradExample.lean#L28)

```lean
PermPaper4Barriers.Grad.Sharp.minor_degree :
∀ {K σ : Type} [inst : Field K] (u : K) (F : PermPaper4Barriers.Grad.Sharp.Ternary K → MvPolynomial σ K),
  (∀ (x : PermPaper4Barriers.Grad.Sharp.Ternary K), (F x).IsHomogeneous 1) →
    (PermPaper4Barriers.Grad.Sharp.minor (MvPolynomial.C u) F).IsHomogeneous 4
```

[`PermPaper4Barriers.Grad.Sharp.minor_eval`](PermPaper4Barriers/GradExample.lean#L34)

```lean
PermPaper4Barriers.Grad.Sharp.minor_eval :
∀ {K σ : Type} [inst : Field K] (u : K) (F : PermPaper4Barriers.Grad.Sharp.Ternary K → MvPolynomial σ K)
  (g : PermPaper4Barriers.Grad.Sharp.Ternary K → K) (p : σ → K),
  (∀ (x : PermPaper4Barriers.Grad.Sharp.Ternary K), (MvPolynomial.eval p) (F x) = g x) →
    (MvPolynomial.eval p) (PermPaper4Barriers.Grad.Sharp.minor (MvPolynomial.C u) F) =
      PermPaper4Barriers.Grad.Sharp.minor u g
```

[`PermPaper4Barriers.Grad.Sharp.family_degree`](PermPaper4Barriers/GradExample.lean#L57)

```lean
PermPaper4Barriers.Grad.Sharp.family_degree :
∀ {K σ : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Sharp.Cell K 3).range ≃ₗ[K] σ → K)
  (x : PermPaper4Barriers.Grad.Sharp.Ternary K), (PermPaper4Barriers.Grad.Sharp.family e x).IsHomogeneous 1
```

[`PermPaper4Barriers.Grad.Sharp.family_eval`](PermPaper4Barriers/GradExample.lean#L60)

```lean
PermPaper4Barriers.Grad.Sharp.family_eval :
∀ {K σ : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Sharp.Cell K 3).range ≃ₗ[K] σ → K)
  (F : PermPaper4Barriers.Grad.Forms PermPaper4Barriers.Grad.Sharp.Cell K 3)
  (x : PermPaper4Barriers.Grad.Sharp.Ternary K),
  (MvPolynomial.eval ((PermPaper4Barriers.Grad.coords e) F)) (PermPaper4Barriers.Grad.Sharp.family e x) =
    PermPaper4Barriers.Grad.Sharp.sliceEval F x
```

[`PermPaper4Barriers.Grad.Sharp.quartic`](PermPaper4Barriers/GradExample.lean#L79)

```lean
PermPaper4Barriers.Grad.Sharp.quartic :
∀ {K σ : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Sharp.Cell K 3).range ≃ₗ[K] σ → K),
  (PermPaper4Barriers.Grad.Sharp.obstruction e).IsHomogeneous 4
```

[`PermPaper4Barriers.Grad.Sharp.obstruction_split`](PermPaper4Barriers/GradExample.lean#L82)

```lean
PermPaper4Barriers.Grad.Sharp.obstruction_split :
∀ {K σ : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Sharp.Cell K 3).range ≃ₗ[K] σ → K)
  (z : Fin 3 × PermPaper4Barriers.Grad.Sharp.Cell → K),
  (MvPolynomial.eval (PermPaper4Barriers.Grad.node e z)) (PermPaper4Barriers.Grad.Sharp.obstruction e) = 0
```

[`PermPaper4Barriers.Grad.Sharp.obstruction_target`](PermPaper4Barriers/GradExample.lean#L86)

```lean
PermPaper4Barriers.Grad.Sharp.obstruction_target :
∀ {K σ : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Sharp.Cell K 3).range ≃ₗ[K] σ → K),
  (MvPolynomial.eval ((PermPaper4Barriers.Grad.coords e) (PermPaper4Barriers.Grad.Sharp.permanent K)))
      (PermPaper4Barriers.Grad.Sharp.obstruction e) =
    -24
```

[`PermPaper4Barriers.Grad.Sharp.obstruction_exact`](PermPaper4Barriers/GradExample.lean#L90)

```lean
PermPaper4Barriers.Grad.Sharp.obstruction_exact :
∀ {K σ : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Sharp.Cell K 3).range ≃ₗ[K] σ → K),
  (PermPaper4Barriers.Grad.Sharp.obstruction e).totalDegree = 4
```

[`PermPaper4Barriers.Grad.Sharp.target_eq_permanent`](PermPaper4Barriers/GradExample.lean#L98)

```lean
PermPaper4Barriers.Grad.Sharp.target_eq_permanent :
∀ {K : Type} [inst : Field K], PermPaper4Barriers.Grad.target K 3 = PermPaper4Barriers.Grad.Sharp.permanent K
```

[`PermPaper4Barriers.Grad.Sharp.sharpness`](PermPaper4Barriers/GradExample.lean#L110)

```lean
PermPaper4Barriers.Grad.Sharp.sharpness :
∀ {K σ : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Sharp.Cell K 3).range ≃ₗ[K] σ → K),
  have p := (PermPaper4Barriers.Grad.coords e) (PermPaper4Barriers.Grad.target K 3);
  ∃ Q,
    PermPaper4Barriers.Grad.IdentityOn (Set.range (PermPaper4Barriers.Grad.node e))
        (∑ j, Q j * PermPaper4Barriers.Grad.residual Unit p j) ∧
      (∀ i < 4,
          ∑ j,
              (MvPolynomial.eval fun ij => p ij.2)
                  (PermPaper4Barriers.Grad.block (Q j) (Finsupp.single () i)) *
                p j =
            -1) ∧
        (Finset.univ.sup fun j => (Q j).totalDegree) = 3
```

</details>

<details>
<summary>PermPaper4Barriers.GradHessian · 10 条源码定理 · 40 个内核声明</summary>

[`PermPaper4Barriers.Grad.Sharp.polar_product`](PermPaper4Barriers/GradHessian.lean#L37)

```lean
PermPaper4Barriers.Grad.Sharp.polar_product :
∀ {K : Type} [inst : Field K] (A : Matrix (Fin 3) (Fin 3) K)
  (x y z : PermPaper4Barriers.Grad.Sharp.Ternary K),
  PermPaper4Barriers.Grad.Sharp.polar (PermPaper4Barriers.Grad.Sharp.product A) x y z =
    A.mulVec x 0 * (A.mulVec y 1 * A.mulVec z 2 + A.mulVec y 2 * A.mulVec z 1) +
        A.mulVec x 1 * (A.mulVec y 0 * A.mulVec z 2 + A.mulVec y 2 * A.mulVec z 0) +
      A.mulVec x 2 * (A.mulVec y 0 * A.mulVec z 1 + A.mulVec y 1 * A.mulVec z 0)
```

[`PermPaper4Barriers.Grad.Sharp.hessian_product`](PermPaper4Barriers/GradHessian.lean#L48)

```lean
PermPaper4Barriers.Grad.Sharp.hessian_product :
∀ {K : Type} [inst : Field K] (A : Matrix (Fin 3) (Fin 3) K) (x : PermPaper4Barriers.Grad.Sharp.Ternary K),
  PermPaper4Barriers.Grad.Sharp.hessian (PermPaper4Barriers.Grad.Sharp.product A) x =
    A.transpose * PermPaper4Barriers.Grad.Sharp.xyzHessian (A.mulVec x) * A
```

[`PermPaper4Barriers.Grad.Sharp.hdet_product`](PermPaper4Barriers/GradHessian.lean#L56)

```lean
PermPaper4Barriers.Grad.Sharp.hdet_product :
∀ {K : Type} [inst : Field K] (A : Matrix (Fin 3) (Fin 3) K),
  PermPaper4Barriers.Grad.Sharp.hdet (PermPaper4Barriers.Grad.Sharp.product A) = fun x =>
    2 * A.det ^ 2 * PermPaper4Barriers.Grad.Sharp.product A x
```

[`PermPaper4Barriers.Grad.Sharp.minor_product`](PermPaper4Barriers/GradHessian.lean#L63)

```lean
PermPaper4Barriers.Grad.Sharp.minor_product :
∀ {K : Type} [inst : Field K] (u : K) (A : Matrix (Fin 3) (Fin 3) K),
  PermPaper4Barriers.Grad.Sharp.minor u (PermPaper4Barriers.Grad.Sharp.product A) = 0
```

[`PermPaper4Barriers.Grad.Sharp.hessian_specimen`](PermPaper4Barriers/GradHessian.lean#L71)

```lean
PermPaper4Barriers.Grad.Sharp.hessian_specimen :
∀ {K : Type} [inst : Field K] (x : PermPaper4Barriers.Grad.Sharp.Ternary K),
  PermPaper4Barriers.Grad.Sharp.hessian PermPaper4Barriers.Grad.Sharp.specimen x =
    !![2 * x 1, 2 * x 0, 0; 2 * x 0, 0, 0; 0, 0, 6 * x 2]
```

[`PermPaper4Barriers.Grad.Sharp.hdet_specimen`](PermPaper4Barriers/GradHessian.lean#L77)

```lean
PermPaper4Barriers.Grad.Sharp.hdet_specimen :
∀ {K : Type} [inst : Field K] (x : PermPaper4Barriers.Grad.Sharp.Ternary K),
  PermPaper4Barriers.Grad.Sharp.hdet PermPaper4Barriers.Grad.Sharp.specimen x = -24 * x 0 ^ 2 * x 2
```

[`PermPaper4Barriers.Grad.Sharp.minor_specimen`](PermPaper4Barriers/GradHessian.lean#L82)

```lean
PermPaper4Barriers.Grad.Sharp.minor_specimen :
∀ {K : Type} [inst : Field K] [CharZero K],
  PermPaper4Barriers.Grad.Sharp.minor 2⁻¹ PermPaper4Barriers.Grad.Sharp.specimen = -24
```

[`PermPaper4Barriers.Grad.Sharp.split_slice`](PermPaper4Barriers/GradHessian.lean#L95)

```lean
PermPaper4Barriers.Grad.Sharp.split_slice :
∀ {K : Type} [inst : Field K] (z : Fin 3 × PermPaper4Barriers.Grad.Sharp.Cell → K),
  PermPaper4Barriers.Grad.Sharp.sliceEval (PermPaper4Barriers.Grad.splitForm z) =
    PermPaper4Barriers.Grad.Sharp.product (PermPaper4Barriers.Grad.Sharp.sliceMatrix z)
```

[`PermPaper4Barriers.Grad.Sharp.perms_three`](PermPaper4Barriers/GradHessian.lean#L114)

```lean
PermPaper4Barriers.Grad.Sharp.perms_three :
Finset.univ =
  {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1}
```

[`PermPaper4Barriers.Grad.Sharp.permanent_slice`](PermPaper4Barriers/GradHessian.lean#L123)

```lean
PermPaper4Barriers.Grad.Sharp.permanent_slice :
∀ {K : Type} [inst : Field K],
  PermPaper4Barriers.Grad.Sharp.sliceEval (PermPaper4Barriers.Grad.Sharp.permanent K) =
    PermPaper4Barriers.Grad.Sharp.specimen
```

</details>

<details>
<summary>PermPaper4Barriers.GradModel · 42 条源码定理 · 88 个内核声明</summary>

[`PermPaper4Barriers.Grad.slice_sum`](PermPaper4Barriers/GradModel.lean#L39)

```lean
PermPaper4Barriers.Grad.slice_sum :
∀ {K σ : Type} [inst : Field K] {α : Type} (s : Finset α) {d : ℕ} (f : α → (σ → K) → K),
  (∀ i ∈ s, PermPaper4Barriers.Grad.Slice d (f i)) → PermPaper4Barriers.Grad.Slice d fun y => ∑ i ∈ s, f i y
```

[`PermPaper4Barriers.Grad.slice_coeff`](PermPaper4Barriers/GradModel.lean#L50)

```lean
PermPaper4Barriers.Grad.slice_coeff :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : DecidableEq ι] (x : ι → σ → K) (i : ι)
  (p : MvPolynomial (ι × σ) K) (a : ι →₀ ℕ),
  PermPaper4Barriers.Grad.Slice (a i) fun y =>
    ((PermPaper4Barriers.Grad.expand (Function.update x i y)) p).coeff a
```

[`PermPaper4Barriers.Grad.expand_eval`](PermPaper4Barriers/GradModel.lean#L88)

```lean
PermPaper4Barriers.Grad.expand_eval :
∀ {K ι σ : Type} [inst : Field K] (x : ι → σ → K) (z : ι → K) (p : MvPolynomial (ι × σ) K),
  (MvPolynomial.eval z) ((PermPaper4Barriers.Grad.expand x) p) =
    (MvPolynomial.eval fun ij => x ij.1 ij.2 * z ij.1) p
```

[`PermPaper4Barriers.Grad.transport`](PermPaper4Barriers/GradModel.lean#L97)

```lean
PermPaper4Barriers.Grad.transport :
∀ {K ι σ : Type} [inst : Field K] [DecidableEq ι] [Fintype ι] {B : ℕ} [Infinite K] {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (p : MvPolynomial (ι × σ) K),
        (∀ (x : ι → σ → K), (∀ (i : ι), x i ∈ T) → (MvPolynomial.eval fun ij => x ij.1 ij.2) p = 0) →
          ∀ (a : ι →₀ ℕ),
            (∀ (i : ι), a i ≤ B) → ∀ (x : ι → σ → K), ((PermPaper4Barriers.Grad.expand x) p).coeff a = 0
```

[`PermPaper4Barriers.Grad.trunc_mul`](PermPaper4Barriers/GradModel.lean#L134)

```lean
PermPaper4Barriers.Grad.trunc_mul :
∀ {K ι : Type} [inst : Field K] [DecidableEq ι] {B : ℕ} {p : MvPolynomial ι K},
  PermPaper4Barriers.Grad.Truncated B p →
    ∀ (q : MvPolynomial ι K), PermPaper4Barriers.Grad.Truncated B (p * q)
```

[`PermPaper4Barriers.Grad.mass_bound`](PermPaper4Barriers/GradModel.lean#L147)

```lean
PermPaper4Barriers.Grad.mass_bound :
∀ {ι : Type} [inst : Fintype ι] {B : ℕ} (a : ι →₀ ℕ),
  (∀ (i : ι), a i ≤ B) → (a.sum fun x m => m) ≤ B * Fintype.card ι
```

[`PermPaper4Barriers.Grad.inversion`](PermPaper4Barriers/GradModel.lean#L152)

```lean
PermPaper4Barriers.Grad.inversion :
∀ {K ι : Type} [inst : Field K] [DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} (q : MvPolynomial ι K),
  PermPaper4Barriers.Grad.Truncated B (q * (PermPaper4Barriers.Grad.linearSum ι K - 1) - 1) →
    ∀ (a : ι →₀ ℕ), (∀ (i : ι), a i ≤ B) → q.coeff a = -↑a.multinomial
```

[`PermPaper4Barriers.Grad.multinomial_formula`](PermPaper4Barriers/GradModel.lean#L175)

```lean
PermPaper4Barriers.Grad.multinomial_formula :
∀ {K ι : Type} [inst : Field K] [inst_1 : Fintype ι] [CharZero K] (a : ι →₀ ℕ),
  ↑a.multinomial = ↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial ∧ ↑a.multinomial ≠ 0
```

[`PermPaper4Barriers.Grad.degree_expand`](PermPaper4Barriers/GradModel.lean#L186)

```lean
PermPaper4Barriers.Grad.degree_expand :
∀ {K ι σ : Type} [inst : Field K] (x : ι → σ → K) (p : MvPolynomial (ι × σ) K),
  ((PermPaper4Barriers.Grad.expand x) p).totalDegree ≤ p.totalDegree
```

[`PermPaper4Barriers.Grad.expand_residual`](PermPaper4Barriers/GradModel.lean#L205)

```lean
PermPaper4Barriers.Grad.expand_residual :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : Fintype ι] (P : σ → K) (j : σ),
  (PermPaper4Barriers.Grad.expand fun x => P) (PermPaper4Barriers.Grad.residual ι P j) =
    MvPolynomial.C (P j) * (PermPaper4Barriers.Grad.linearSum ι K - 1)
```

[`PermPaper4Barriers.Grad.all_blocks`](PermPaper4Barriers/GradModel.lean#L219)

```lean
PermPaper4Barriers.Grad.all_blocks :
∀ {K ι σ : Type} [inst : Field K] [DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} [inst_3 : Fintype σ]
  [CharZero K] {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K),
        PermPaper4Barriers.Grad.IdentityOn T (∑ j, Q j * PermPaper4Barriers.Grad.residual ι P j) →
          ∀ (a : ι →₀ ℕ),
            (∀ (i : ι), a i ≤ B) →
              (PermPaper4Barriers.Grad.paired P Q).coeff a =
                  -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
                (PermPaper4Barriers.Grad.paired P Q).coeff a ≠ 0
```

[`PermPaper4Barriers.Grad.exponential_barrier`](PermPaper4Barriers/GradModel.lean#L235)

```lean
PermPaper4Barriers.Grad.exponential_barrier :
∀ {K ι σ : Type} [inst : Field K] [DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} [inst_3 : Fintype σ]
  [CharZero K] {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K),
        PermPaper4Barriers.Grad.IdentityOn T (∑ j, Q j * PermPaper4Barriers.Grad.residual ι P j) →
          (B + 1) ^ Fintype.card ι ≤ (PermPaper4Barriers.Grad.paired P Q).support.card ∧
            B * Fintype.card ι ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

[`PermPaper4Barriers.Grad.read_diag`](PermPaper4Barriers/GradModel.lean#L263)

```lean
PermPaper4Barriers.Grad.read_diag :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : Fintype ι] [inst_2 : Fintype σ] (P l : σ → K),
  (PermPaper4Barriers.Grad.expand fun x => P) (PermPaper4Barriers.Grad.residualRead ι P l) =
    MvPolynomial.C (∑ j, l j * P j) * (PermPaper4Barriers.Grad.linearSum ι K - 1)
```

[`PermPaper4Barriers.Grad.sum_degree`](PermPaper4Barriers/GradModel.lean#L270)

```lean
PermPaper4Barriers.Grad.sum_degree :
∀ {K ι : Type} [inst : Field K] [inst_1 : Fintype ι],
  (PermPaper4Barriers.Grad.linearSum ι K - 1).totalDegree ≤ 1
```

[`PermPaper4Barriers.Grad.missing_top`](PermPaper4Barriers/GradModel.lean#L275)

```lean
PermPaper4Barriers.Grad.missing_top :
∀ {K ι : Type} [inst : Field K] [DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} (a : ι →₀ ℕ) (c : K) (d : ℕ),
  d + 1 + ∑ i, Min.min (a i) B ≤ B * Fintype.card ι →
    ((MvPolynomial.monomial a) c * (PermPaper4Barriers.Grad.linearSum ι K - 1) ^ d).coeff
        (PermPaper4Barriers.Grad.boxIndex B fun x => ⟨B, ⋯⟩) =
      0
```

[`PermPaper4Barriers.Grad.nonlinear_exclusion`](PermPaper4Barriers/GradModel.lean#L295)

```lean
PermPaper4Barriers.Grad.nonlinear_exclusion :
∀ {K ι σ : Type} [inst : Field K] [DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} [inst_3 : Fintype σ]
  [CharZero K] {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ {τ : Type} [inst_5 : Fintype τ] (P : σ → K) (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ)
        (d : τ → ℕ) (l : (t : τ) → Fin (d t + 1) → σ → K),
        (∀ (t : τ) (x : ι → σ → K),
            ∃ c, (PermPaper4Barriers.Grad.expand x) (H t) = (MvPolynomial.monomial (a t)) c) →
          (∀ (t : τ), d t + 1 + ∑ i, Min.min ((a t) i) B ≤ B * Fintype.card ι) →
            ¬PermPaper4Barriers.Grad.IdentityOn T
                (∑ t, H t * ∏ j, PermPaper4Barriers.Grad.residualRead ι P (l t j))
```

[`PermPaper4Barriers.Grad.open_identity`](PermPaper4Barriers/GradModel.lean#L325)

```lean
PermPaper4Barriers.Grad.open_identity :
∀ {K σ : Type} [inst : Field K] [CharZero K] {X : Type} (z : X → MvPolynomial σ K) (g : MvPolynomial σ K),
  g ≠ 0 →
    ∀ (p : MvPolynomial X K),
      (∀ (u : σ → K),
          (MvPolynomial.eval u) g ≠ 0 → (MvPolynomial.eval fun i => (MvPolynomial.eval u) (z i)) p = 1) →
        ∀ (u : σ → K), (MvPolynomial.eval fun i => (MvPolynomial.eval u) (z i)) p = 1
```

[`PermPaper4Barriers.Grad.extend_from_slots`](PermPaper4Barriers/GradModel.lean#L347)

```lean
PermPaper4Barriers.Grad.extend_from_slots :
∀ {K ι σ : Type} [inst : Field K] [CharZero K] {T : Set (σ → K)} {X : Type} (z : ι × σ → MvPolynomial X K)
  (g : MvPolynomial X K),
  g ≠ 0 →
    ∀ (p : MvPolynomial (ι × σ) K),
      (∀ (x : ι → σ → K),
          (∀ (i : ι), x i ∈ T) → ∃ u, ∀ (ij : ι × σ), (MvPolynomial.eval u) (z ij) = x ij.1 ij.2) →
        (∀ (u : X → K),
            (MvPolynomial.eval u) g ≠ 0 → (MvPolynomial.eval fun ij => (MvPolynomial.eval u) (z ij)) p = 1) →
          PermPaper4Barriers.Grad.IdentityOn T p
```

[`PermPaper4Barriers.Grad.paired_blocks`](PermPaper4Barriers/GradModel.lean#L357)

```lean
PermPaper4Barriers.Grad.paired_blocks :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : Fintype σ] (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K)
  (a : ι →₀ ℕ),
  (PermPaper4Barriers.Grad.paired P Q).coeff a =
    ∑ j, ((PermPaper4Barriers.Grad.expand fun x => P) (Q j)).coeff a * P j
```

[`PermPaper4Barriers.Grad.vector_support`](PermPaper4Barriers/GradModel.lean#L367)

```lean
PermPaper4Barriers.Grad.vector_support :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} [inst_3 : Fintype σ]
  [CharZero K] {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K),
        PermPaper4Barriers.Grad.IdentityOn T (∑ j, Q j * PermPaper4Barriers.Grad.residual ι P j) →
          (B + 1) ^ Fintype.card ι ≤ (PermPaper4Barriers.Grad.diagonalSupport P Q).card ∧
            (PermPaper4Barriers.Grad.boxIndex B fun x => ⟨B, ⋯⟩) ∈
                PermPaper4Barriers.Grad.diagonalSupport P Q ∧
              ∀ (a : ι →₀ ℕ),
                (∀ (i : ι), a i ≤ B) → ∃ j, ((PermPaper4Barriers.Grad.expand fun x => P) (Q j)).coeff a ≠ 0
```

[`PermPaper4Barriers.Grad.reassemble`](PermPaper4Barriers/GradModel.lean#L391)

```lean
PermPaper4Barriers.Grad.reassemble :
∀ {K ι σ : Type} [inst : Field K] (p : MvPolynomial (ι × σ) K),
  ∑ a ∈ (PermPaper4Barriers.Grad.graded p).support, PermPaper4Barriers.Grad.block p a = p
```

[`PermPaper4Barriers.Grad.block_eval`](PermPaper4Barriers/GradModel.lean#L403)

```lean
PermPaper4Barriers.Grad.block_eval :
∀ {K ι σ : Type} [inst : Field K] (p : MvPolynomial (ι × σ) K) (x : ι → σ → K) (a : ι →₀ ℕ),
  (MvPolynomial.eval fun ij => x ij.1 ij.2) (PermPaper4Barriers.Grad.block p a) =
    ((PermPaper4Barriers.Grad.expand x) p).coeff a
```

[`PermPaper4Barriers.Grad.homogeneous`](PermPaper4Barriers/GradModel.lean#L415)

```lean
PermPaper4Barriers.Grad.homogeneous :
∀ {K ι σ : Type} [inst : Field K] (p : MvPolynomial (ι × σ) K) (x : ι → σ → K) (a : ι →₀ ℕ),
  (PermPaper4Barriers.Grad.expand x) (PermPaper4Barriers.Grad.block p a) =
    (MvPolynomial.monomial a) (((PermPaper4Barriers.Grad.expand x) p).coeff a)
```

[`PermPaper4Barriers.Grad.recurrence`](PermPaper4Barriers/GradModel.lean#L452)

```lean
PermPaper4Barriers.Grad.recurrence :
∀ {K ι : Type} [inst : Field K] [inst_1 : DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} (q : MvPolynomial ι K),
  PermPaper4Barriers.Grad.Truncated B (q * (PermPaper4Barriers.Grad.linearSum ι K - 1) - 1) →
    ∀ (a : ι →₀ ℕ),
      (∀ (i : ι), a i ≤ B) →
        q.coeff a = ∑ i ∈ a.support, q.coeff (a - Finsupp.single i 1) - if 0 = a then 1 else 0
```

[`PermPaper4Barriers.Grad.diagonal_recurrence`](PermPaper4Barriers/GradModel.lean#L470)

```lean
PermPaper4Barriers.Grad.diagonal_recurrence :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} [inst_3 : Fintype σ]
  [CharZero K] {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K),
        PermPaper4Barriers.Grad.IdentityOn T (∑ j, Q j * PermPaper4Barriers.Grad.residual ι P j) →
          ∀ (a : ι →₀ ℕ),
            (∀ (i : ι), a i ≤ B) →
              (PermPaper4Barriers.Grad.paired P Q).coeff a =
                ∑ i ∈ a.support, (PermPaper4Barriers.Grad.paired P Q).coeff (a - Finsupp.single i 1) -
                  if 0 = a then 1 else 0
```

[`PermPaper4Barriers.Grad.actual_blocks`](PermPaper4Barriers/GradModel.lean#L481)

```lean
PermPaper4Barriers.Grad.actual_blocks :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : DecidableEq ι] [inst_2 : Fintype ι] {B : ℕ} [inst_3 : Fintype σ]
  [CharZero K] {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K),
        PermPaper4Barriers.Grad.IdentityOn T (∑ j, Q j * PermPaper4Barriers.Grad.residual ι P j) →
          (∀ (a : ι →₀ ℕ),
              (∀ (i : ι), a i ≤ B) →
                ∑ j, (MvPolynomial.eval fun ij => P ij.2) (PermPaper4Barriers.Grad.block (Q j) a) * P j =
                    -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
                  ∃ j, PermPaper4Barriers.Grad.block (Q j) a ≠ 0) ∧
            (PermPaper4Barriers.Grad.boxIndex B fun x => ⟨B, ⋯⟩) ∈ PermPaper4Barriers.Grad.supportSet Q ∧
              (B + 1) ^ Fintype.card ι ≤ (PermPaper4Barriers.Grad.supportSet Q).card ∧
                B * Fintype.card ι ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

[`PermPaper4Barriers.Grad.forms_finite`](PermPaper4Barriers/GradModel.lean#L510)

```lean
PermPaper4Barriers.Grad.forms_finite :
∀ (I K : Type) [Fintype I] [inst : Field K] (D : ℕ), Module.Finite K (PermPaper4Barriers.Grad.Forms I K D)
```

[`PermPaper4Barriers.Grad.linear_degree`](PermPaper4Barriers/GradModel.lean#L518)

```lean
PermPaper4Barriers.Grad.linear_degree :
∀ {I K : Type} [inst : Field K] [inst_1 : Fintype I] (v : I → K),
  (PermPaper4Barriers.Grad.linear v).IsHomogeneous 1
```

[`PermPaper4Barriers.Grad.linear_eval`](PermPaper4Barriers/GradModel.lean#L521)

```lean
PermPaper4Barriers.Grad.linear_eval :
∀ {I K : Type} [inst : Field K] [inst_1 : Fintype I] (v x : I → K),
  (MvPolynomial.eval x) (PermPaper4Barriers.Grad.linear v) = x ⬝ᵥ v
```

[`PermPaper4Barriers.Grad.point_span`](PermPaper4Barriers/GradModel.lean#L537)

```lean
PermPaper4Barriers.Grad.point_span :
∀ {I K : Type} [inst : Field K] [Fintype I] {n : ℕ} [CharZero K]
  (l : Module.Dual K (PermPaper4Barriers.Grad.Forms I K n)),
  l ∈ Submodule.span K (Set.range PermPaper4Barriers.Grad.point)
```

[`PermPaper4Barriers.Grad.slots_parametric`](PermPaper4Barriers/GradModel.lean#L551)

```lean
PermPaper4Barriers.Grad.slots_parametric :
∀ {I K : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} [CharZero K]
  (l : Module.Dual K (PermPaper4Barriers.Grad.Forms I K n)),
  ∃ p, ∀ (z : Fin n × I → K), (MvPolynomial.eval z) p = l (PermPaper4Barriers.Grad.splitForm z)
```

[`PermPaper4Barriers.Grad.faithful`](PermPaper4Barriers/GradModel.lean#L577)

```lean
PermPaper4Barriers.Grad.faithful :
∀ {I K : Type} [inst : Field K] [Fintype I] {n : ℕ} [CharZero K],
  0 < n → Function.Injective ⇑(PermPaper4Barriers.Grad.gradient I K n)
```

[`PermPaper4Barriers.Grad.read_linear`](PermPaper4Barriers/GradModel.lean#L586)

```lean
PermPaper4Barriers.Grad.read_linear :
∀ {I K : Type} [inst : Field K] [inst_1 : Fintype I] (v : I → K) (i : I),
  (MvPolynomial.pderiv i) (PermPaper4Barriers.Grad.linear v) = MvPolynomial.C (v i)
```

[`PermPaper4Barriers.Grad.read_product`](PermPaper4Barriers/GradModel.lean#L591)

```lean
PermPaper4Barriers.Grad.read_product :
∀ {I K : Type} [inst : Field K] {n : ℕ} (i : I) (s : Finset (Fin n)) (f : Fin n → MvPolynomial I K),
  (MvPolynomial.pderiv i) (∏ j ∈ s, f j) = ∑ j ∈ s, (MvPolynomial.pderiv i) (f j) * ∏ k ∈ s.erase j, f k
```

[`PermPaper4Barriers.Grad.physical_derivative`](PermPaper4Barriers/GradModel.lean#L604)

```lean
PermPaper4Barriers.Grad.physical_derivative :
∀ {I K : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} (z : Fin n × I → K) (i : I),
  (PermPaper4Barriers.Grad.gradient I K n) (PermPaper4Barriers.Grad.splitForm z) i =
    ∑ j,
      MvPolynomial.C (z (j, i)) * ∏ k ∈ Finset.univ.erase j, PermPaper4Barriers.Grad.linear fun t => z (k, t)
```

[`PermPaper4Barriers.Grad.absorb`](PermPaper4Barriers/GradModel.lean#L610)

```lean
PermPaper4Barriers.Grad.absorb :
∀ {I K : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ},
  0 < n →
    ∀ (z : Fin n × I → K) (t : K),
      t • PermPaper4Barriers.Grad.splitForm z ∈ Set.range PermPaper4Barriers.Grad.splitForm
```

[`PermPaper4Barriers.Grad.cone`](PermPaper4Barriers/GradModel.lean#L633)

```lean
PermPaper4Barriers.Grad.cone :
∀ {I K σ : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  0 < n →
    ∀ x ∈ Set.range (PermPaper4Barriers.Grad.node e),
      ∀ (t : K), (fun j => x j * t) ∈ Set.range (PermPaper4Barriers.Grad.node e)
```

[`PermPaper4Barriers.Grad.slot_eval`](PermPaper4Barriers/GradModel.lean#L646)

```lean
PermPaper4Barriers.Grad.slot_eval :
∀ {I K σ : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} [inst_2 : CharZero K]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) (j : σ) (z : Fin n × I → K),
  (MvPolynomial.eval z) (PermPaper4Barriers.Grad.slotPoly e j) = PermPaper4Barriers.Grad.node e z j
```

[`PermPaper4Barriers.Grad.slot_surjection`](PermPaper4Barriers/GradModel.lean#L652)

```lean
PermPaper4Barriers.Grad.slot_surjection :
∀ {I K σ ι : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} [inst_2 : CharZero K]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) (x : ι → σ → K),
  (∀ (i : ι), x i ∈ Set.range (PermPaper4Barriers.Grad.node e)) →
    ∃ u, ∀ (ij : ι × σ), (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij) = x ij.1 ij.2
```

[`PermPaper4Barriers.Grad.open_gradient_barrier`](PermPaper4Barriers/GradModel.lean#L661)

```lean
PermPaper4Barriers.Grad.open_gradient_barrier :
∀ {I K σ ι : Type} [inst : Field K] [inst_1 : Fintype I] {n B : ℕ} [inst_2 : CharZero K]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [inst_3 : DecidableEq ι]
  [inst_4 : Fintype ι] [inst_5 : Fintype σ],
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful B (Set.range (PermPaper4Barriers.Grad.node e)) →
      ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (Q : σ → MvPolynomial (ι × σ) K)
        (g : MvPolynomial (ι × Fin n × I) K),
        g ≠ 0 →
          (∀ (u : ι × Fin n × I → K),
              (MvPolynomial.eval u) g ≠ 0 →
                (MvPolynomial.eval fun ij => (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
                    (∑ j, Q j * PermPaper4Barriers.Grad.residual ι ((PermPaper4Barriers.Grad.coords e) P) j) =
                  1) →
            (∀ (a : ι →₀ ℕ),
                (∀ (i : ι), a i ≤ B) →
                  (PermPaper4Barriers.Grad.paired ((PermPaper4Barriers.Grad.coords e) P) Q).coeff a =
                      -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
                    (PermPaper4Barriers.Grad.paired ((PermPaper4Barriers.Grad.coords e) P) Q).coeff a ≠ 0) ∧
              (B + 1) ^ Fintype.card ι ≤
                  (PermPaper4Barriers.Grad.diagonalSupport ((PermPaper4Barriers.Grad.coords e) P) Q).card ∧
                B * Fintype.card ι ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

[`PermPaper4Barriers.Grad.open_actual_blocks`](PermPaper4Barriers/GradModel.lean#L676)

```lean
PermPaper4Barriers.Grad.open_actual_blocks :
∀ {I K σ ι : Type} [inst : Field K] [inst_1 : Fintype I] {n B : ℕ} [inst_2 : CharZero K]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [inst_3 : DecidableEq ι]
  [inst_4 : Fintype ι] [inst_5 : Fintype σ],
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful B (Set.range (PermPaper4Barriers.Grad.node e)) →
      ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (Q : σ → MvPolynomial (ι × σ) K)
        (g : MvPolynomial (ι × Fin n × I) K),
        g ≠ 0 →
          (∀ (u : ι × Fin n × I → K),
              (MvPolynomial.eval u) g ≠ 0 →
                (MvPolynomial.eval fun ij => (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
                    (∑ j, Q j * PermPaper4Barriers.Grad.residual ι ((PermPaper4Barriers.Grad.coords e) P) j) =
                  1) →
            (∀ (a : ι →₀ ℕ),
                (∀ (i : ι), a i ≤ B) →
                  ∑ j,
                        (MvPolynomial.eval fun ij => (PermPaper4Barriers.Grad.coords e) P ij.2)
                            (PermPaper4Barriers.Grad.block (Q j) a) *
                          (PermPaper4Barriers.Grad.coords e) P j =
                      -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
                    ∃ j, PermPaper4Barriers.Grad.block (Q j) a ≠ 0) ∧
              (PermPaper4Barriers.Grad.boxIndex B fun x => ⟨B, ⋯⟩) ∈ PermPaper4Barriers.Grad.supportSet Q ∧
                (B + 1) ^ Fintype.card ι ≤ (PermPaper4Barriers.Grad.supportSet Q).card ∧
                  B * Fintype.card ι ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

[`PermPaper4Barriers.Grad.open_nonlinear`](PermPaper4Barriers/GradModel.lean#L690)

```lean
PermPaper4Barriers.Grad.open_nonlinear :
∀ {I K σ ι : Type} [inst : Field K] [inst_1 : Fintype I] {n B : ℕ} [inst_2 : CharZero K]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [DecidableEq ι] [inst_4 : Fintype ι]
  [inst_5 : Fintype σ] {τ : Type} [inst_6 : Fintype τ],
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful B (Set.range (PermPaper4Barriers.Grad.node e)) →
      ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ)
        (d : τ → ℕ) (l : (t : τ) → Fin (d t + 1) → σ → K),
        (∀ (t : τ) (x : ι → σ → K),
            ∃ c, (PermPaper4Barriers.Grad.expand x) (H t) = (MvPolynomial.monomial (a t)) c) →
          (∀ (t : τ), d t + 1 + ∑ i, Min.min ((a t) i) B ≤ B * Fintype.card ι) →
            ∀ (g : MvPolynomial (ι × Fin n × I) K),
              g ≠ 0 →
                ¬∀ (u : ι × Fin n × I → K),
                    (MvPolynomial.eval u) g ≠ 0 →
                      (MvPolynomial.eval fun ij =>
                            (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
                          (∑ t,
                            H t *
                              ∏ j,
                                PermPaper4Barriers.Grad.residualRead ι ((PermPaper4Barriers.Grad.coords e) P)
                                  (l t j)) =
                        1
```

</details>

<details>
<summary>PermPaper4Barriers.GradPhysical · 10 条源码定理 · 30 个内核声明</summary>

[`PermPaper4Barriers.Grad.principal_inside`](PermPaper4Barriers/GradPhysical.lean#L25)

```lean
PermPaper4Barriers.Grad.principal_inside :
∀ {K I : Type} [inst : Field K] {U : Set (I → K)},
  PermPaper4Barriers.Grad.ZariskiOpen U →
    U.Nonempty → ∃ g, g ≠ 0 ∧ ∀ (u : I → K), (MvPolynomial.eval u) g ≠ 0 → u ∈ U
```

[`PermPaper4Barriers.Grad.scaling_iff`](PermPaper4Barriers/GradPhysical.lean#L32)

```lean
PermPaper4Barriers.Grad.scaling_iff :
∀ {K σ ι : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype ι] (f : MvPolynomial (ι × σ) K) (a : ι →₀ ℕ),
  (∀ (x : ι → σ → K), ∃ c, (PermPaper4Barriers.Grad.expand x) f = (MvPolynomial.monomial a) c) ↔
    ∀ (x : ι → σ → K) (z : ι → K),
      (MvPolynomial.eval fun ij => x ij.1 ij.2 * z ij.1) f =
        (MvPolynomial.eval fun ij => x ij.1 ij.2) f * ∏ i, z i ^ a i
```

[`PermPaper4Barriers.Grad.parents_eval`](PermPaper4Barriers/GradPhysical.lean#L54)

```lean
PermPaper4Barriers.Grad.parents_eval :
∀ {K σ I ι : Type} [inst : Field K] [inst_1 : CharZero K] {n : ℕ} [inst_2 : Fintype I]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) (u : ι × Fin n × I → K) (ij : ι × σ),
  (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij) = PermPaper4Barriers.Grad.parents e u ij
```

[`PermPaper4Barriers.Grad.open_parent_identity`](PermPaper4Barriers/GradPhysical.lean#L60)

```lean
PermPaper4Barriers.Grad.open_parent_identity :
∀ {K σ I ι : Type} [inst : Field K] [CharZero K] {n : ℕ} [inst_2 : Fintype I]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) {U : Set (ι × Fin n × I → K)},
  PermPaper4Barriers.Grad.ZariskiOpen U →
    U.Nonempty →
      ∀ (f : MvPolynomial (ι × σ) K),
        (∀ u ∈ U, (MvPolynomial.eval (PermPaper4Barriers.Grad.parents e u)) f = 1) →
          PermPaper4Barriers.Grad.IdentityOn (Set.range (PermPaper4Barriers.Grad.node e)) f
```

[`PermPaper4Barriers.Grad.alln_faithful`](PermPaper4Barriers/GradPhysical.lean#L72)

```lean
PermPaper4Barriers.Grad.alln_faithful :
∀ {K σ I : Type} [inst : Field K] [CharZero K] {n : ℕ} [inst_2 : Fintype I] [Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful (PermPaper4Barriers.Grad.bound n)
      (Set.range (PermPaper4Barriers.Grad.node e))
```

[`PermPaper4Barriers.Grad.alln_secant`](PermPaper4Barriers/GradPhysical.lean#L80)

```lean
PermPaper4Barriers.Grad.alln_secant :
∀ {K σ I : Type} [inst : Field K] [CharZero K] {n : ℕ} [inst_2 : Fintype I] [Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) (m : ℕ),
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful (PermPaper4Barriers.Grad.bound n * m)
      (PermPaper4Barriers.Grad.secantCone (Fin m) (Set.range (PermPaper4Barriers.Grad.node e)))
```

[`PermPaper4Barriers.Grad.alln_pure_residual`](PermPaper4Barriers/GradPhysical.lean#L84)

```lean
PermPaper4Barriers.Grad.alln_pure_residual :
∀ {K σ I ι : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype ι] {n : ℕ} [inst_3 : Fintype I] [Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  2 ≤ n →
    ∀ {U : Set (ι × Fin n × I → K)},
      PermPaper4Barriers.Grad.ZariskiOpen U →
        U.Nonempty →
          ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (f : MvPolynomial σ K),
            MvPolynomial.constantCoeff f = 0 →
              f.totalDegree ≤ PermPaper4Barriers.Grad.bound n * Fintype.card ι →
                ¬∀ u ∈ U,
                    (MvPolynomial.eval (PermPaper4Barriers.Grad.parents e u))
                        ((MvPolynomial.aeval
                            (PermPaper4Barriers.Grad.residual ι ((PermPaper4Barriers.Grad.coords e) P)))
                          f) =
                      1
```

[`PermPaper4Barriers.Grad.alln_nonlinear`](PermPaper4Barriers/GradPhysical.lean#L95)

```lean
PermPaper4Barriers.Grad.alln_nonlinear :
∀ {K σ I ι : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype ι] {n : ℕ} [inst_3 : Fintype I]
  [inst_4 : Fintype σ] (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [DecidableEq ι]
  {τ : Type} [inst_6 : Fintype τ],
  2 ≤ n →
    ∀ {U : Set (ι × Fin n × I → K)},
      PermPaper4Barriers.Grad.ZariskiOpen U →
        U.Nonempty →
          ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ)
            (d : τ → ℕ) (l : (t : τ) → Fin (d t + 1) → σ → K),
            (∀ (t : τ) (x : ι → σ → K) (z : ι → K),
                (MvPolynomial.eval fun ij => x ij.1 ij.2 * z ij.1) (H t) =
                  (MvPolynomial.eval fun ij => x ij.1 ij.2) (H t) * ∏ i, z i ^ (a t) i) →
              (∀ (t : τ),
                  d t + 1 + ∑ i, Min.min ((a t) i) (PermPaper4Barriers.Grad.bound n) ≤
                    PermPaper4Barriers.Grad.bound n * Fintype.card ι) →
                ¬∀ u ∈ U,
                    (MvPolynomial.eval (PermPaper4Barriers.Grad.parents e u))
                        (∑ t,
                          H t *
                            ∏ j,
                              PermPaper4Barriers.Grad.residualRead ι ((PermPaper4Barriers.Grad.coords e) P)
                                (l t j)) =
                      1
```

[`PermPaper4Barriers.Grad.gradient_on_open`](PermPaper4Barriers/GradPhysical.lean#L108)

```lean
PermPaper4Barriers.Grad.gradient_on_open :
∀ {K σ I ι : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype ι] {n : ℕ} [inst_3 : Fintype I]
  [inst_4 : Fintype σ] (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K)
  [inst_5 : DecidableEq ι] {b : ℕ},
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful b (Set.range (PermPaper4Barriers.Grad.node e)) →
      ∀ {U : Set (ι × Fin n × I → K)},
        PermPaper4Barriers.Grad.ZariskiOpen U →
          U.Nonempty →
            ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (Q : σ → MvPolynomial (ι × σ) K),
              (∀ u ∈ U,
                  ∑ j,
                      (MvPolynomial.eval (PermPaper4Barriers.Grad.parents e u)) (Q j) *
                        (∑ i, PermPaper4Barriers.Grad.parents e u (i, j) -
                          (PermPaper4Barriers.Grad.coords e) P j) =
                    1) →
                (∀ (a : ι →₀ ℕ),
                    (∀ (i : ι), a i ≤ b) →
                      ∑ j,
                            (MvPolynomial.eval fun ij => (PermPaper4Barriers.Grad.coords e) P ij.2)
                                (PermPaper4Barriers.Grad.block (Q j) a) *
                              (PermPaper4Barriers.Grad.coords e) P j =
                          -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
                        ∃ j, PermPaper4Barriers.Grad.block (Q j) a ≠ 0) ∧
                  (PermPaper4Barriers.Grad.boxIndex b fun x => ⟨b, ⋯⟩) ∈
                      PermPaper4Barriers.Grad.supportSet Q ∧
                    (b + 1) ^ Fintype.card ι ≤ (PermPaper4Barriers.Grad.supportSet Q).card ∧
                      b * Fintype.card ι ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

[`PermPaper4Barriers.Grad.permanent_gradient`](PermPaper4Barriers/GradPhysical.lean#L134)

```lean
PermPaper4Barriers.Grad.permanent_gradient :
∀ {K σ : Type} [inst : Field K] [CharZero K] {n : ℕ} [inst_2 : Fintype σ] (m : ℕ),
  2 ≤ n →
    ∀ (E : ↥(PermPaper4Barriers.Grad.gradient (Fin n × Fin n) K n).range ≃ₗ[K] σ → K)
      {U : Set (Fin m × Fin n × Fin n × Fin n → K)},
      PermPaper4Barriers.Grad.ZariskiOpen U →
        U.Nonempty →
          ∀ (Q : σ → MvPolynomial (Fin m × σ) K),
            (∀ u ∈ U,
                ∑ j,
                    (MvPolynomial.eval (PermPaper4Barriers.Grad.parents E u)) (Q j) *
                      (∑ i, PermPaper4Barriers.Grad.parents E u (i, j) -
                        (PermPaper4Barriers.Grad.coords E) (PermPaper4Barriers.Grad.target K n) j) =
                  1) →
              have p := (PermPaper4Barriers.Grad.coords E) (PermPaper4Barriers.Grad.target K n);
              (∀ (a : Fin m →₀ ℕ),
                  (∀ (i : Fin m), a i ≤ PermPaper4Barriers.Grad.bound n) →
                    ∑ j, (MvPolynomial.eval fun ij => p ij.2) (PermPaper4Barriers.Grad.block (Q j) a) * p j =
                        -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
                      ∃ j, PermPaper4Barriers.Grad.block (Q j) a ≠ 0) ∧
                (PermPaper4Barriers.Grad.boxIndex (PermPaper4Barriers.Grad.bound n) fun x =>
                      ⟨PermPaper4Barriers.Grad.bound n, ⋯⟩) ∈
                    PermPaper4Barriers.Grad.supportSet Q ∧
                  (PermPaper4Barriers.Grad.bound n + 1) ^ m ≤ (PermPaper4Barriers.Grad.supportSet Q).card ∧
                    PermPaper4Barriers.Grad.bound n * m ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

</details>

<details>
<summary>PermPaper4Barriers.GradQuadratic · 12 条源码定理 · 36 个内核声明</summary>

[`PermPaper4Barriers.Grad.quadratic_rep`](PermPaper4Barriers/GradQuadratic.lean#L19)

```lean
PermPaper4Barriers.Grad.quadratic_rep :
∀ {σ K R : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R] [Fintype σ] (E : R →ₗ[K] σ → K)
  (p : MvPolynomial σ K), p.IsHomogeneous 2 → PermPaper4Barriers.Grad.BilinearRep E p
```

[`PermPaper4Barriers.Grad.quadratic_span`](PermPaper4Barriers/GradQuadratic.lean#L40)

```lean
PermPaper4Barriers.Grad.quadratic_span :
∀ {K R : Type} [inst : Field K] [inst_1 : CommRing R] [inst_2 : Algebra K R] [CharZero K] (V : Submodule K R)
  (B : R → R → K),
  (∀ (x y : R), B x y = B y x) →
    (∀ (x y z : R), B (x + y) z = B x z + B y z) →
      (∀ x ∈ V, ∀ y ∈ V, B (x * y) (x * y) = 0) → ∀ f ∈ V ^ 2, ∀ g ∈ V ^ 2, B f g = 0
```

[`PermPaper4Barriers.Grad.split_quadratic`](PermPaper4Barriers/GradQuadratic.lean#L78)

```lean
PermPaper4Barriers.Grad.split_quadratic :
∀ {I σ K : Type} [inst : Field K] [Fintype σ] [CharZero K] [inst_3 : Fintype I]
  (e : PermPaper4Barriers.Grad.Forms I K 2 →ₗ[K] σ → K),
  Function.Surjective ⇑e →
    ∀ (f : MvPolynomial σ K),
      f.IsHomogeneous 2 →
        (∀ (z : Fin 2 × I → K), (MvPolynomial.eval (e (PermPaper4Barriers.Grad.splitForm z))) f = 0) → f = 0
```

[`PermPaper4Barriers.Grad.quadratic_faithful`](PermPaper4Barriers/GradQuadratic.lean#L102)

```lean
PermPaper4Barriers.Grad.quadratic_faithful :
∀ {I σ K : Type} [inst : Field K] [Fintype σ] [CharZero K] [inst_3 : Fintype I]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K 2).range ≃ₗ[K] σ → K),
  PermPaper4Barriers.Grad.Faithful 2 (Set.range (PermPaper4Barriers.Grad.node e))
```

[`PermPaper4Barriers.Grad.quadratic_secant`](PermPaper4Barriers/GradQuadratic.lean#L121)

```lean
PermPaper4Barriers.Grad.quadratic_secant :
∀ {I σ K : Type} [inst : Field K] [Fintype σ] [CharZero K] [inst_3 : Fintype I]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K 2).range ≃ₗ[K] σ → K) (m : ℕ),
  PermPaper4Barriers.Grad.Faithful (2 * m)
    (PermPaper4Barriers.Grad.secantCone (Fin m) (Set.range (PermPaper4Barriers.Grad.node e)))
```

[`PermPaper4Barriers.Grad.quadratic_gradient`](PermPaper4Barriers/GradQuadratic.lean#L128)

```lean
PermPaper4Barriers.Grad.quadratic_gradient :
∀ {I σ K : Type} [inst : Field K] [inst_1 : Fintype σ] [inst_2 : CharZero K] [inst_3 : Fintype I]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K 2).range ≃ₗ[K] σ → K) {ι : Type} [inst_4 : Fintype ι]
  [inst_5 : DecidableEq ι] (P : PermPaper4Barriers.Grad.Forms I K 2) (Q : σ → MvPolynomial (ι × σ) K)
  (g : MvPolynomial (ι × Fin 2 × I) K),
  g ≠ 0 →
    (∀ (u : ι × Fin 2 × I → K),
        (MvPolynomial.eval u) g ≠ 0 →
          (MvPolynomial.eval fun ij => (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
              (∑ j, Q j * PermPaper4Barriers.Grad.residual ι ((PermPaper4Barriers.Grad.coords e) P) j) =
            1) →
      (∀ (a : ι →₀ ℕ),
          (∀ (i : ι), a i ≤ 2) →
            ∑ j,
                  (MvPolynomial.eval fun ij => (PermPaper4Barriers.Grad.coords e) P ij.2)
                      (PermPaper4Barriers.Grad.block (Q j) a) *
                    (PermPaper4Barriers.Grad.coords e) P j =
                -(↑(∑ i, a i).factorial / ∏ i, ↑(a i).factorial) ∧
              ∃ j, PermPaper4Barriers.Grad.block (Q j) a ≠ 0) ∧
        (PermPaper4Barriers.Grad.boxIndex 2 fun x => ⟨2, ⋯⟩) ∈ PermPaper4Barriers.Grad.supportSet Q ∧
          3 ^ Fintype.card ι ≤ (PermPaper4Barriers.Grad.supportSet Q).card ∧
            2 * Fintype.card ι ≤ Finset.univ.sup fun j => (Q j).totalDegree
```

[`PermPaper4Barriers.Grad.quadratic_nonlinear`](PermPaper4Barriers/GradQuadratic.lean#L141)

```lean
PermPaper4Barriers.Grad.quadratic_nonlinear :
∀ {I σ K : Type} [inst : Field K] [inst_1 : Fintype σ] [inst_2 : CharZero K] [inst_3 : Fintype I]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K 2).range ≃ₗ[K] σ → K) {ι : Type} [inst_4 : Fintype ι]
  [DecidableEq ι] {τ : Type} [inst_6 : Fintype τ] (P : PermPaper4Barriers.Grad.Forms I K 2)
  (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ) (d : τ → ℕ) (l : (t : τ) → Fin (d t + 1) → σ → K),
  (∀ (t : τ) (x : ι → σ → K),
      ∃ c, (PermPaper4Barriers.Grad.expand x) (H t) = (MvPolynomial.monomial (a t)) c) →
    (∀ (t : τ), d t + 1 + ∑ i, Min.min ((a t) i) 2 ≤ 2 * Fintype.card ι) →
      ∀ (g : MvPolynomial (ι × Fin 2 × I) K),
        g ≠ 0 →
          ¬∀ (u : ι × Fin 2 × I → K),
              (MvPolynomial.eval u) g ≠ 0 →
                (MvPolynomial.eval fun ij => (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
                    (∑ t,
                      H t *
                        ∏ j,
                          PermPaper4Barriers.Grad.residualRead ι ((PermPaper4Barriers.Grad.coords e) P)
                            (l t j)) =
                  1
```

[`PermPaper4Barriers.Grad.Quad.determinant_split`](PermPaper4Barriers/GradQuadratic.lean#L170)

```lean
PermPaper4Barriers.Grad.Quad.determinant_split :
∀ {K : Type} [inst : Field K] (z : Fin 2 × PermPaper4Barriers.Grad.Quad.Cell → K),
  (PermPaper4Barriers.Grad.Quad.hessian (PermPaper4Barriers.Grad.splitForm z)).det = 0
```

[`PermPaper4Barriers.Grad.Quad.determinant_squareSum`](PermPaper4Barriers/GradQuadratic.lean#L187)

```lean
PermPaper4Barriers.Grad.Quad.determinant_squareSum :
∀ {K : Type} [inst : Field K],
  (PermPaper4Barriers.Grad.Quad.hessian (PermPaper4Barriers.Grad.Quad.squareSum K)).det = 8
```

[`PermPaper4Barriers.Grad.Quad.poly_eval`](PermPaper4Barriers/GradQuadratic.lean#L202)

```lean
PermPaper4Barriers.Grad.Quad.poly_eval :
∀ {σ K : Type} [inst : Field K] [inst_1 : Fintype σ] [inst_2 : CharZero K]
  (u : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Quad.Cell K 2).range ≃ₗ[K] σ → K)
  (f : PermPaper4Barriers.Grad.Forms PermPaper4Barriers.Grad.Quad.Cell K 2),
  (MvPolynomial.eval ((PermPaper4Barriers.Grad.coords u) f)) (PermPaper4Barriers.Grad.Quad.poly u).det =
    (PermPaper4Barriers.Grad.Quad.hessian f).det
```

[`PermPaper4Barriers.Grad.Quad.poly_cubic`](PermPaper4Barriers/GradQuadratic.lean#L223)

```lean
PermPaper4Barriers.Grad.Quad.poly_cubic :
∀ {σ K : Type} [inst : Field K] [inst_1 : Fintype σ] [inst_2 : CharZero K]
  (u : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Quad.Cell K 2).range ≃ₗ[K] σ → K),
  (PermPaper4Barriers.Grad.Quad.poly u).det.IsHomogeneous 3
```

[`PermPaper4Barriers.Grad.Quad.cubic_failure`](PermPaper4Barriers/GradQuadratic.lean#L232)

```lean
PermPaper4Barriers.Grad.Quad.cubic_failure :
∀ {σ K : Type} [inst : Field K] [Fintype σ] [CharZero K]
  (u : ↥(PermPaper4Barriers.Grad.gradient PermPaper4Barriers.Grad.Quad.Cell K 2).range ≃ₗ[K] σ → K),
  ¬PermPaper4Barriers.Grad.Faithful 3 (Set.range (PermPaper4Barriers.Grad.node u))
```

</details>

<details>
<summary>PermPaper4Barriers.GradSecant · 8 条源码定理 · 14 个内核声明</summary>

[`PermPaper4Barriers.Grad.sumInputs_eval`](PermPaper4Barriers/GradSecant.lean#L20)

```lean
PermPaper4Barriers.Grad.sumInputs_eval :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : Fintype ι] (x : ι → σ → K) (f : MvPolynomial σ K),
  (MvPolynomial.eval fun ij => x ij.1 ij.2) ((MvPolynomial.aeval (PermPaper4Barriers.Grad.sumInputs ι)) f) =
    (MvPolynomial.eval (∑ i, x i)) f
```

[`PermPaper4Barriers.Grad.sumInputs_diagonal`](PermPaper4Barriers/GradSecant.lean#L28)

```lean
PermPaper4Barriers.Grad.sumInputs_diagonal :
∀ {K σ : Type} [inst : Field K] [CharZero K] (ι : Type) [inst_2 : Fintype ι] (q : σ → K)
  (f : MvPolynomial σ K) {d : ℕ},
  f.IsHomogeneous d →
    (PermPaper4Barriers.Grad.expand fun x => q)
        ((MvPolynomial.aeval (PermPaper4Barriers.Grad.sumInputs ι)) f) =
      MvPolynomial.C ((MvPolynomial.eval q) f) * PermPaper4Barriers.Grad.linearSum ι K ^ d
```

[`PermPaper4Barriers.Grad.secant_total`](PermPaper4Barriers/GradSecant.lean#L42)

```lean
PermPaper4Barriers.Grad.secant_total :
∀ {K σ : Type} [inst : Field K] [CharZero K] {B : ℕ} {T : Set (σ → K)} (ι : Type) [inst_2 : Fintype ι],
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (f : MvPolynomial σ K),
        f.totalDegree ≤ B * Fintype.card ι →
          (∀ (x : ι → σ → K), (∀ (i : ι), x i ∈ T) → (MvPolynomial.eval (∑ i, x i)) f = 0) → f = 0
```

[`PermPaper4Barriers.Grad.secant_faithful`](PermPaper4Barriers/GradSecant.lean#L74)

```lean
PermPaper4Barriers.Grad.secant_faithful :
∀ {K σ : Type} [inst : Field K] [CharZero K] {B : ℕ} {T : Set (σ → K)} (ι : Type) [inst_2 : Fintype ι],
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      PermPaper4Barriers.Grad.Faithful (B * Fintype.card ι) (PermPaper4Barriers.Grad.secantCone ι T)
```

[`PermPaper4Barriers.Grad.translate_degree`](PermPaper4Barriers/GradSecant.lean#L82)

```lean
PermPaper4Barriers.Grad.translate_degree :
∀ {K σ : Type} [inst : Field K] (P : σ → K) (f : MvPolynomial σ K),
  ((MvPolynomial.aeval fun j => MvPolynomial.X j - MvPolynomial.C (P j)) f).totalDegree ≤ f.totalDegree
```

[`PermPaper4Barriers.Grad.pure_residual`](PermPaper4Barriers/GradSecant.lean#L97)

```lean
PermPaper4Barriers.Grad.pure_residual :
∀ {K ι σ : Type} [inst : Field K] [CharZero K] [inst_2 : Fintype ι] {B : ℕ} {T : Set (σ → K)},
  PermPaper4Barriers.Grad.Faithful B T →
    (∀ y ∈ T, ∀ (t : K), (fun j => y j * t) ∈ T) →
      ∀ (P : σ → K) (f : MvPolynomial σ K),
        MvPolynomial.constantCoeff f = 0 →
          f.totalDegree ≤ B * Fintype.card ι →
            ¬PermPaper4Barriers.Grad.IdentityOn T
                ((MvPolynomial.aeval (PermPaper4Barriers.Grad.residual ι P)) f)
```

[`PermPaper4Barriers.Grad.gradient_secant`](PermPaper4Barriers/GradSecant.lean#L120)

```lean
PermPaper4Barriers.Grad.gradient_secant :
∀ {K σ : Type} [inst : Field K] [CharZero K] {B : ℕ} {I : Type} [inst_2 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) (m : ℕ),
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful B (Set.range (PermPaper4Barriers.Grad.node e)) →
      PermPaper4Barriers.Grad.Faithful (B * m)
        (PermPaper4Barriers.Grad.secantCone (Fin m) (Set.range (PermPaper4Barriers.Grad.node e)))
```

[`PermPaper4Barriers.Grad.open_pure_residual`](PermPaper4Barriers/GradSecant.lean#L124)

```lean
PermPaper4Barriers.Grad.open_pure_residual :
∀ {K ι σ : Type} [inst : Field K] [inst_1 : CharZero K] [inst_2 : Fintype ι] {B : ℕ} {I : Type}
  [inst_3 : Fintype I] {n : ℕ} (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  2 ≤ n →
    PermPaper4Barriers.Grad.Faithful B (Set.range (PermPaper4Barriers.Grad.node e)) →
      ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (f : MvPolynomial σ K),
        MvPolynomial.constantCoeff f = 0 →
          f.totalDegree ≤ B * Fintype.card ι →
            ∀ (g : MvPolynomial (ι × Fin n × I) K),
              g ≠ 0 →
                ¬∀ (u : ι × Fin n × I → K),
                    (MvPolynomial.eval u) g ≠ 0 →
                      (MvPolynomial.eval fun ij =>
                            (MvPolynomial.eval u) (PermPaper4Barriers.Grad.allSlots e ij))
                          ((MvPolynomial.aeval
                              (PermPaper4Barriers.Grad.residual ι ((PermPaper4Barriers.Grad.coords e) P)))
                            f) =
                        1
```

</details>


### Remark 3　命名槽坐标

<details>
<summary>PermPaper4Barriers.SlotBatch · 3 条源码定理 · 9 个内核声明</summary>

[`PermPaper4Barriers.Slot.extra`](PermPaper4Barriers/SlotBatch.lean#L13)

```lean
PermPaper4Barriers.Slot.extra :
∀ {K I : Type} [inst : Field K] {n : ℕ} (k : Fin n) (r : I) {t : Finset (Fin n)},
  k ∈ t →
    ∀ {f : PermPaper4Barriers.Slot.Input n I K → K},
      f ∈ PermPaper4Barriers.Slot.tests (t.erase k) →
        (fun z => z (k, r) * f z) ∈ PermPaper4Barriers.Slot.tests t
```

[`PermPaper4Barriers.Slot.part`](PermPaper4Barriers/SlotBatch.lean#L37)

```lean
PermPaper4Barriers.Slot.part :
∀ {K I ι : Type} [inst : Field K] {n : ℕ} [inst_1 : DecidableEq ι] [Nonempty I]
  (Q : MvPolynomial ((ι × Fin n) × I) K) (a : ι × Fin n →₀ ℕ) (u : ι → PermPaper4Barriers.Slot.Input n I K)
  (i : ι) (t : Finset (Fin n)),
  (∀ (k : Fin n), a (i, k) = if k ∈ t then 1 else 0) →
    (fun z => PermPaper4Barriers.Slot.piece Q a (Function.update u i z)) ∈ PermPaper4Barriers.Slot.tests t
```

[`PermPaper4Barriers.Slot.many`](PermPaper4Barriers/SlotBatch.lean#L84)

```lean
PermPaper4Barriers.Slot.many :
∀ {K I σ ι : Type} [inst : Field K] {n : ℕ} [inst_1 : DecidableEq ι] [inst_2 : Fintype I] [Fintype σ]
  [CharZero K] (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  2 ≤ n →
    ∀ (P : σ → K) (s : Finset ι),
      ∃ E,
        E 1 = 1 ∧
          ∀ i ∈ s,
            ∀ (j : σ) (t : Finset (Fin n)),
              t = ∅ ∨ t = Finset.univ →
                ∀ (f : PermPaper4Barriers.Slot.Inputs ι n I K → K),
                  (∀ (u : ι → PermPaper4Barriers.Slot.Input n I K),
                      (fun z => f (Function.update u i z)) ∈ PermPaper4Barriers.Slot.tests t) →
                    (E fun u => PermPaper4Barriers.Grad.node e (u i) j * f u) = P j * E f
```

</details>

<details>
<summary>PermPaper4Barriers.SlotIdentity · 11 条源码定理 · 32 个内核声明</summary>

[`PermPaper4Barriers.Slot.spread_at`](PermPaper4Barriers/SlotIdentity.lean#L18)

```lean
PermPaper4Barriers.Slot.spread_at :
∀ {ι : Type} [inst : Fintype ι] {n : ℕ} (a : ι →₀ ℕ) (p : ι × Fin n),
  (PermPaper4Barriers.Slot.spread n a) p = a p.1
```

[`PermPaper4Barriers.Slot.spread_le`](PermPaper4Barriers/SlotIdentity.lean#L21)

```lean
PermPaper4Barriers.Slot.spread_le :
∀ {ι : Type} [inst : Fintype ι] {n : ℕ},
  2 ≤ n → ∀ (a b : ι →₀ ℕ), PermPaper4Barriers.Slot.spread n a ≤ PermPaper4Barriers.Slot.spread n b ↔ a ≤ b
```

[`PermPaper4Barriers.Slot.residual_eval`](PermPaper4Barriers/SlotIdentity.lean#L36)

```lean
PermPaper4Barriers.Slot.residual_eval :
∀ {K I σ ι : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : Fintype ι] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [inst_3 : CharZero K] (P : σ → K) (j : σ)
  (u : PermPaper4Barriers.Slot.Inputs ι n I K),
  (MvPolynomial.eval (PermPaper4Barriers.Slot.input u)) (PermPaper4Barriers.Slot.residualAt e P j) =
    ∑ i, PermPaper4Barriers.Grad.node e (u i) j - P j
```

[`PermPaper4Barriers.Slot.dilate`](PermPaper4Barriers/SlotIdentity.lean#L42)

```lean
PermPaper4Barriers.Slot.dilate :
∀ {K I σ ι : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K)
  (u : PermPaper4Barriers.Slot.Inputs ι n I K) (v : ι × Fin n → K) (i : ι) (j : σ),
  PermPaper4Barriers.Grad.node e (fun t => u i t * v (i, t.1)) j =
    PermPaper4Barriers.Grad.node e (u i) j * ∏ k, v (i, k)
```

[`PermPaper4Barriers.Slot.expanded`](PermPaper4Barriers/SlotIdentity.lean#L55)

```lean
PermPaper4Barriers.Slot.expanded :
∀ {K I σ ι : Type} [inst : Field K] [inst_1 : Fintype I] [DecidableEq ι] [inst_3 : Fintype ι] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [inst_4 : CharZero K] (P : σ → K) (j : σ)
  (u : PermPaper4Barriers.Slot.Inputs ι n I K),
  (PermPaper4Barriers.Grad.expand (PermPaper4Barriers.Slot.unpack u))
      (PermPaper4Barriers.Slot.residualAt e P j) =
    ∑ i,
        (MvPolynomial.monomial (PermPaper4Barriers.Slot.spread n (Finsupp.single i 1)))
          (PermPaper4Barriers.Grad.node e (u i) j) -
      MvPolynomial.C (P j)
```

[`PermPaper4Barriers.Slot.local_terms`](PermPaper4Barriers/SlotIdentity.lean#L70)

```lean
PermPaper4Barriers.Slot.local_terms :
∀ {K I σ ι : Type} [inst : Field K] [inst_1 : Fintype I] [DecidableEq ι] [inst_3 : Fintype ι] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [inst_4 : CharZero K],
  2 ≤ n →
    ∀ (P : σ → K) (j : σ) (Q : PermPaper4Barriers.Slot.Poly ι n I K)
      (u : PermPaper4Barriers.Slot.Inputs ι n I K) (a : ι →₀ ℕ),
      PermPaper4Barriers.Slot.piece (PermPaper4Barriers.Slot.residualAt e P j * Q)
          (PermPaper4Barriers.Slot.spread n a) u =
        ∑ i ∈ a.support,
            PermPaper4Barriers.Grad.node e (u i) j *
              PermPaper4Barriers.Slot.piece Q (PermPaper4Barriers.Slot.spread n (a - Finsupp.single i 1)) u -
          P j * PermPaper4Barriers.Slot.piece Q (PermPaper4Barriers.Slot.spread n a) u
```

[`PermPaper4Barriers.Slot.everywhere`](PermPaper4Barriers/SlotIdentity.lean#L85)

```lean
PermPaper4Barriers.Slot.everywhere :
∀ {K I σ ι : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : Fintype σ] [inst_3 : Fintype ι] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [inst_4 : CharZero K]
  {U : Set ((ι × Fin n) × I → K)},
  PermPaper4Barriers.Grad.ZariskiOpen U →
    U.Nonempty →
      ∀ (P : σ → K) (Q : σ → PermPaper4Barriers.Slot.Poly ι n I K),
        (∀ (u : PermPaper4Barriers.Slot.Inputs ι n I K),
            PermPaper4Barriers.Slot.input u ∈ U → PermPaper4Barriers.Slot.holds e P Q u) →
          ∑ j, PermPaper4Barriers.Slot.residualAt e P j * Q j = 1
```

[`PermPaper4Barriers.Slot.balanced`](PermPaper4Barriers/SlotIdentity.lean#L102)

```lean
PermPaper4Barriers.Slot.balanced :
∀ {K I σ ι : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : Fintype σ] [inst_3 : DecidableEq ι]
  [inst_4 : Fintype ι] {n : ℕ} (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K)
  [inst_5 : CharZero K] [Nonempty I],
  2 ≤ n →
    ∀ (P : σ → K) (Q : σ → PermPaper4Barriers.Slot.Poly ι n I K),
      ∑ j, PermPaper4Barriers.Slot.residualAt e P j * Q j = 1 →
        ∃ c,
          (∀ (a : ι →₀ ℕ),
              (∀ (i : ι), a i ≤ 2) →
                c a = ∑ i ∈ a.support, c (a - Finsupp.single i 1) - if 0 = a then 1 else 0) ∧
            ∀ (a : ι →₀ ℕ),
              c a ≠ 0 → ∃ j u, PermPaper4Barriers.Slot.piece (Q j) (PermPaper4Barriers.Slot.spread n a) u ≠ 0
```

[`PermPaper4Barriers.Slot.negative`](PermPaper4Barriers/SlotIdentity.lean#L148)

```lean
PermPaper4Barriers.Slot.negative :
∀ {K ι : Type} [inst : Field K] [inst_1 : DecidableEq ι] (c : (ι →₀ ℕ) → K),
  (∀ (a : ι →₀ ℕ),
      (∀ (i : ι), a i ≤ 2) → c a = ∑ i ∈ a.support, c (a - Finsupp.single i 1) - if 0 = a then 1 else 0) →
    ∀ (a : ι →₀ ℕ), (∀ (i : ι), a i ≤ 2) → ∃ d, 0 < d ∧ c a = -↑d
```

[`PermPaper4Barriers.Slot.named_slots`](PermPaper4Barriers/SlotIdentity.lean#L171)

```lean
PermPaper4Barriers.Slot.named_slots :
∀ {K I σ ι : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : Fintype σ] [DecidableEq ι]
  [inst_4 : Fintype ι] {n : ℕ} (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) [CharZero K]
  [Nonempty I],
  2 ≤ n →
    ∀ {U : Set ((ι × Fin n) × I → K)},
      PermPaper4Barriers.Grad.ZariskiOpen U →
        U.Nonempty →
          ∀ (P : PermPaper4Barriers.Grad.Forms I K n) (Q : σ → PermPaper4Barriers.Slot.Poly ι n I K),
            (∀ (u : PermPaper4Barriers.Slot.Inputs ι n I K),
                PermPaper4Barriers.Slot.input u ∈ U →
                  PermPaper4Barriers.Slot.holds e ((PermPaper4Barriers.Grad.coords e) P) Q u) →
              (∀ (a : ι →₀ ℕ),
                  (∀ (i : ι), a i ≤ 2) →
                    ∃ j, PermPaper4Barriers.Grad.block (Q j) (PermPaper4Barriers.Slot.spread n a) ≠ 0) ∧
                2 * n * Fintype.card ι ≤ Finset.univ.sup fun j => MvPolynomial.totalDegree (Q j)
```

[`PermPaper4Barriers.Slot.permanent`](PermPaper4Barriers/SlotIdentity.lean#L200)

```lean
PermPaper4Barriers.Slot.permanent :
∀ {K σ : Type} [inst : Field K] [inst_1 : Fintype σ] {n : ℕ} [CharZero K] (m : ℕ),
  2 ≤ n →
    ∀ (E : ↥(PermPaper4Barriers.Grad.gradient (Fin n × Fin n) K n).range ≃ₗ[K] σ → K)
      {U : Set ((Fin m × Fin n) × Fin n × Fin n → K)},
      PermPaper4Barriers.Grad.ZariskiOpen U →
        U.Nonempty →
          ∀ (Q : σ → PermPaper4Barriers.Slot.Poly (Fin m) n (Fin n × Fin n) K),
            (∀ (u : PermPaper4Barriers.Slot.Inputs (Fin m) n (Fin n × Fin n) K),
                PermPaper4Barriers.Slot.input u ∈ U →
                  PermPaper4Barriers.Slot.holds E
                    ((PermPaper4Barriers.Grad.coords E) (PermPaper4Barriers.Grad.target K n)) Q u) →
              PermPaper4Barriers.Slot.spread n
                    (PermPaper4Barriers.Grad.boxIndex 2 fun x =>
                      ⟨2, PermPaper4Barriers.Slot.permanent._proof_1⟩) ∈
                  PermPaper4Barriers.Slot.namedSupport Q ∧
                3 ^ m ≤ (PermPaper4Barriers.Slot.namedSupport Q).card ∧
                  2 * n * m ≤ Finset.univ.sup fun j => MvPolynomial.totalDegree (Q j)
```

</details>

<details>
<summary>PermPaper4Barriers.SlotMoment · 8 条源码定理 · 31 个内核声明</summary>

[`PermPaper4Barriers.Slot.mark_linear`](PermPaper4Barriers/SlotMoment.lean#L21)

```lean
PermPaper4Barriers.Slot.mark_linear :
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} (r : Fin n → I) (v : I → K),
  (MvPolynomial.aeval (PermPaper4Barriers.Slot.mark r)) (PermPaper4Barriers.Grad.linear v) =
    ∑ j, MvPolynomial.C (v (r j)) * MvPolynomial.X j
```

[`PermPaper4Barriers.Slot.word`](PermPaper4Barriers/SlotMoment.lean#L27)

```lean
PermPaper4Barriers.Slot.word :
∀ {K : Type} [inst : Field K] {n : ℕ} (t : Finset (Fin n)) (f : Fin n → Fin n),
  ∏ i ∈ t, MvPolynomial.X (f i) = (MvPolynomial.monomial (∑ i ∈ t, Finsupp.single (f i) 1)) 1
```

[`PermPaper4Barriers.Slot.word_test`](PermPaper4Barriers/SlotMoment.lean#L36)

```lean
PermPaper4Barriers.Slot.word_test :
∀ {n : ℕ} (f : Fin n → Fin n),
  ∑ i, Finsupp.single (f i) 1 = PermPaper4Barriers.Band.sqIdx Finset.univ ↔ Function.Bijective f
```

[`PermPaper4Barriers.Slot.sum_slots`](PermPaper4Barriers/SlotMoment.lean#L51)

```lean
PermPaper4Barriers.Slot.sum_slots :
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} (r : Fin n → I)
  (z : PermPaper4Barriers.Slot.Input n I K),
  ∑ p, ∏ k, PermPaper4Barriers.Slot.permute p z (k, r k) =
    (PermPaper4Barriers.Slot.read r) (PermPaper4Barriers.Grad.splitForm z)
```

[`PermPaper4Barriers.Slot.symmetric`](PermPaper4Barriers/SlotMoment.lean#L72)

```lean
PermPaper4Barriers.Slot.symmetric :
∀ {K I σ : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} [Fintype σ] [CharZero K],
  2 ≤ n →
    ∀ (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) (t : Finset (Fin n)),
      t = ∅ ∨ t = Finset.univ →
        ∀ f ∈ PermPaper4Barriers.Slot.tests t,
          ∃ a,
            a.totalDegree ≤ 1 ∧
              ∀ (z : PermPaper4Barriers.Slot.Input n I K),
                ∑ p, f (PermPaper4Barriers.Slot.permute p z) =
                  (MvPolynomial.eval (PermPaper4Barriers.Grad.node e z)) a
```

[`PermPaper4Barriers.Slot.quadrature`](PermPaper4Barriers/SlotMoment.lean#L119)

```lean
PermPaper4Barriers.Slot.quadrature :
∀ {K I σ : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} [CharZero K] [Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  2 ≤ n →
    ∀ (P : σ → K),
      ∃ w,
        ∀ (f : MvPolynomial σ K),
          f.totalDegree ≤ 2 →
            ∑ z ∈ w.support, w z * (MvPolynomial.eval (PermPaper4Barriers.Grad.node e z)) f =
              (MvPolynomial.eval P) f
```

[`PermPaper4Barriers.Slot.invariant`](PermPaper4Barriers/SlotMoment.lean#L142)

```lean
PermPaper4Barriers.Slot.invariant :
∀ {K I σ : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ}
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K) (p : Equiv.Perm (Fin n))
  (z : PermPaper4Barriers.Slot.Input n I K),
  PermPaper4Barriers.Grad.node e (PermPaper4Barriers.Slot.permute p z) = PermPaper4Barriers.Grad.node e z
```

[`PermPaper4Barriers.Slot.moment`](PermPaper4Barriers/SlotMoment.lean#L148)

```lean
PermPaper4Barriers.Slot.moment :
∀ {K I σ : Type} [inst : Field K] [inst_1 : Fintype I] {n : ℕ} [CharZero K] [Fintype σ]
  (e : ↥(PermPaper4Barriers.Grad.gradient I K n).range ≃ₗ[K] σ → K),
  2 ≤ n →
    ∀ (P : σ → K),
      ∃ A x w x_1,
        ∑ a, w a = 1 ∧
          ∀ (j : σ) (t : Finset (Fin n)),
            t = ∅ ∨ t = Finset.univ →
              ∀ f ∈ PermPaper4Barriers.Slot.tests t,
                ∑ a, w a * (PermPaper4Barriers.Grad.node e (x_1 a) j * f (x_1 a)) = P j * ∑ a, w a * f (x_1 a)
```

</details>


### 定理 6　整格、投影和增量

<details>
<summary>PermPaper4Barriers.SmithJump · 8 条源码定理 · 23 个内核声明</summary>

[`PermPaper4Barriers.Smith.rank_sum`](PermPaper4Barriers/SmithJump.lean#L19)

```lean
PermPaper4Barriers.Smith.rank_sum :
∀ {ι κ K : Type} [inst : Field K] [inst_1 : Fintype ι] (P : Matrix κ ι K) (W : Submodule K (ι → K)),
  PermPaper4Barriers.Smith.k P W + PermPaper4Barriers.Smith.c P W = PermPaper4Barriers.Smith.z W
```

[`PermPaper4Barriers.Smith.k_eq`](PermPaper4Barriers/SmithJump.lean#L25)

```lean
PermPaper4Barriers.Smith.k_eq :
∀ {ι κ K : Type} [inst : Field K] [inst_1 : Fintype ι] (P : Matrix κ ι K) (W : Submodule K (ι → K)),
  PermPaper4Barriers.Smith.k P W = PermPaper4Barriers.Smith.z W - PermPaper4Barriers.Smith.c P W
```

[`PermPaper4Barriers.Smith.nonunit_iff_dvd`](PermPaper4Barriers/SmithJump.lean#L37)

```lean
PermPaper4Barriers.Smith.nonunit_iff_dvd :
∀ {R : Type} [inst : CommRing R] [inst_1 : IsDomain R] [inst_2 : IsDiscreteValuationRing R] (t : R),
  Ideal.span {t} = IsLocalRing.maximalIdeal R → ∀ (a : R), ¬IsUnit a ↔ t ∣ a
```

[`PermPaper4Barriers.Smith.jump_smith`](PermPaper4Barriers/SmithJump.lean#L44)

```lean
PermPaper4Barriers.Smith.jump_smith :
∀ {ι κ : Type} [inst : Fintype ι] {R L : Type} [inst_1 : CommRing R] [inst_2 : IsDomain R]
  [inst_3 : IsDiscreteValuationRing R] [inst_4 : Field L] [inst_5 : Algebra R L] [IsFractionRing R L]
  [Fintype κ] (P : Matrix κ ι R) (V : Submodule L (ι → L)) {n : ℕ}
  (s : Module.Basis.SmithNormalForm (PermPaper4Barriers.Smith.projected P V) κ n),
  PermPaper4Barriers.Smith.k (P.map ⇑(Algebra.algebraMap R L)) V = n ∧
    PermPaper4Barriers.Smith.k (P.map ⇑(IsLocalRing.residue R)) (PermPaper4Barriers.Smith.flat R V) +
        PermPaper4Barriers.Smith.nonunits s =
      n
```

[`PermPaper4Barriers.Smith.jump`](PermPaper4Barriers/SmithJump.lean#L57)

```lean
PermPaper4Barriers.Smith.jump :
∀ {ι κ : Type} [inst : Fintype ι] {R L : Type} [inst_1 : CommRing R] [inst_2 : IsDomain R]
  [inst_3 : IsDiscreteValuationRing R] [inst_4 : Field L] [inst_5 : Algebra R L] [IsFractionRing R L]
  [inst_7 : Fintype κ] (P : Matrix κ ι R) (V : Submodule L (ι → L)),
  PermPaper4Barriers.Smith.z (PermPaper4Barriers.Smith.flat R V) = PermPaper4Barriers.Smith.z V ∧
    PermPaper4Barriers.Smith.c (P.map ⇑(IsLocalRing.residue R)) (PermPaper4Barriers.Smith.flat R V) =
        PermPaper4Barriers.Smith.c (P.map ⇑(Algebra.algebraMap R L)) V + PermPaper4Barriers.Smith.tau P V ∧
      PermPaper4Barriers.Smith.k (P.map ⇑(IsLocalRing.residue R)) (PermPaper4Barriers.Smith.flat R V) +
          PermPaper4Barriers.Smith.tau P V =
        PermPaper4Barriers.Smith.k (P.map ⇑(Algebra.algebraMap R L)) V
```

[`PermPaper4Barriers.Smith.tau_bot`](PermPaper4Barriers/SmithJump.lean#L70)

```lean
PermPaper4Barriers.Smith.tau_bot :
∀ {ι κ : Type} [inst : Fintype ι] {R L : Type} [inst_1 : CommRing R] [inst_2 : IsDomain R]
  [inst_3 : IsDiscreteValuationRing R] [inst_4 : Field L] [inst_5 : Algebra R L] [IsFractionRing R L]
  [inst_7 : Fintype κ] (P : Matrix κ ι R), PermPaper4Barriers.Smith.tau P ⊥ = 0
```

[`PermPaper4Barriers.Smith.increments`](PermPaper4Barriers/SmithJump.lean#L81)

```lean
PermPaper4Barriers.Smith.increments :
∀ {ι κ : Type} [inst : Fintype ι] {R L : Type} [inst_1 : CommRing R] [inst_2 : IsDomain R]
  [inst_3 : IsDiscreteValuationRing R] [inst_4 : Field L] [inst_5 : Algebra R L] [IsFractionRing R L]
  [inst_7 : Fintype κ] (P : Matrix κ ι R) (A B : Submodule L (ι → L)),
  PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.z (PermPaper4Barriers.Smith.flat R A)
        (PermPaper4Barriers.Smith.flat R B) =
      PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.z A B ∧
    PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.c (P.map ⇑(IsLocalRing.residue R)))
          (PermPaper4Barriers.Smith.flat R A) (PermPaper4Barriers.Smith.flat R B) =
        PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.c (P.map ⇑(Algebra.algebraMap R L))) A B +
          PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.tau P) A B ∧
      PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.k (P.map ⇑(IsLocalRing.residue R)))
          (PermPaper4Barriers.Smith.flat R A) (PermPaper4Barriers.Smith.flat R B) =
        PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.k (P.map ⇑(Algebra.algebraMap R L))) A B -
          PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.tau P) A B
```

[`PermPaper4Barriers.Smith.prefix_iff`](PermPaper4Barriers/SmithJump.lean#L93)

```lean
PermPaper4Barriers.Smith.prefix_iff :
∀ {ι κ : Type} [inst : Fintype ι] {R L : Type} [inst_1 : CommRing R] [inst_2 : IsDomain R]
  [inst_3 : IsDiscreteValuationRing R] [inst_4 : Field L] [inst_5 : Algebra R L] [IsFractionRing R L]
  [inst_7 : Fintype κ] (P : Matrix κ ι R) (V : ℕ → Submodule L (ι → L)),
  V 0 = ⊥ →
    ∀ (m : ℕ),
      (∀ i < m,
          PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.c (P.map ⇑(IsLocalRing.residue R)))
                (PermPaper4Barriers.Smith.flat R (V i)) (PermPaper4Barriers.Smith.flat R (V (i + 1))) =
              PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.c (P.map ⇑(Algebra.algebraMap R L)))
                (V i) (V (i + 1)) ∧
            PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.k (P.map ⇑(IsLocalRing.residue R)))
                (PermPaper4Barriers.Smith.flat R (V i)) (PermPaper4Barriers.Smith.flat R (V (i + 1))) =
              PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.k (P.map ⇑(Algebra.algebraMap R L)))
                (V i) (V (i + 1))) ↔
        ∀ i ≤ m, PermPaper4Barriers.Smith.tau P (V i) = 0
```

</details>

<details>
<summary>PermPaper4Barriers.SmithLattice · 14 条源码定理 · 27 个内核声明</summary>

[`PermPaper4Barriers.Smith.mem_fiber`](PermPaper4Barriers/SmithLattice.lean#L21)

```lean
PermPaper4Barriers.Smith.mem_fiber :
∀ {ι R K : Type} [inst : CommRing R] [inst_1 : Field K] (φ : R →+* K) {U : Submodule R (ι → R)} {x : ι → R},
  x ∈ U → ⇑φ ∘ x ∈ PermPaper4Barriers.Smith.fiber φ U
```

[`PermPaper4Barriers.Smith.change_projection`](PermPaper4Barriers/SmithLattice.lean#L24)

```lean
PermPaper4Barriers.Smith.change_projection :
∀ {ι κ R K : Type} [inst : CommRing R] [inst_1 : Field K] [inst_2 : Fintype ι] (φ : R →+* K)
  (U : Submodule R (ι → R)) (P : Matrix κ ι R),
  PermPaper4Barriers.Smith.fiber φ (Submodule.map P.mulVecLin U) =
    Submodule.map (P.map ⇑φ).mulVecLin (PermPaper4Barriers.Smith.fiber φ U)
```

[`PermPaper4Barriers.Smith.liftRow_eval`](PermPaper4Barriers/SmithLattice.lean#L43)

```lean
PermPaper4Barriers.Smith.liftRow_eval :
∀ {ι R K : Type} [inst : CommRing R] [inst_1 : Field K] [inst_2 : Fintype ι] (φ : R →+* K)
  (f : Module.Dual R (ι → R)) (x : ι → R), (PermPaper4Barriers.Smith.liftRow φ f) (⇑φ ∘ x) = φ (f x)
```

[`PermPaper4Barriers.Smith.basis_independent`](PermPaper4Barriers/SmithLattice.lean#L50)

```lean
PermPaper4Barriers.Smith.basis_independent :
∀ {ι R K : Type} [inst : CommRing R] [inst_1 : Field K] [Fintype ι] (φ : R →+* K)
  (b : Module.Basis ι R (ι → R)), LinearIndependent K fun i => ⇑φ ∘ b i
```

[`PermPaper4Barriers.Smith.diag_ne`](PermPaper4Barriers/SmithLattice.lean#L62)

```lean
PermPaper4Barriers.Smith.diag_ne :
∀ {ι R : Type} [inst : CommRing R] {U : Submodule R (ι → R)} {n : ℕ} (s : Module.Basis.SmithNormalForm U ι n)
  [Nontrivial R] (i : Fin n), s.a i ≠ 0
```

[`PermPaper4Barriers.Smith.fiber_diagonal`](PermPaper4Barriers/SmithLattice.lean#L68)

```lean
PermPaper4Barriers.Smith.fiber_diagonal :
∀ {ι R K : Type} [inst : CommRing R] [inst_1 : Field K] {U : Submodule R (ι → R)} {n : ℕ}
  (s : Module.Basis.SmithNormalForm U ι n) (φ : R →+* K),
  PermPaper4Barriers.Smith.fiber φ U = Submodule.span K (Set.range fun i => ⇑φ ∘ s.bM (s.f ↑i))
```

[`PermPaper4Barriers.Smith.fiber_rank`](PermPaper4Barriers/SmithLattice.lean#L99)

```lean
PermPaper4Barriers.Smith.fiber_rank :
∀ {ι R K : Type} [inst : CommRing R] [inst_1 : Field K] [Fintype ι] {U : Submodule R (ι → R)} {n : ℕ}
  (s : Module.Basis.SmithNormalForm U ι n) (φ : R →+* K),
  Module.finrank K ↥(PermPaper4Barriers.Smith.fiber φ U) = Nat.card { i // φ (s.a i) ≠ 0 }
```

[`PermPaper4Barriers.Smith.generic_rank`](PermPaper4Barriers/SmithLattice.lean#L115)

```lean
PermPaper4Barriers.Smith.generic_rank :
∀ {ι R : Type} [inst : CommRing R] [Fintype ι] {U : Submodule R (ι → R)} {n : ℕ}
  (s : Module.Basis.SmithNormalForm U ι n) [IsDomain R] (L : Type) [inst_3 : Field L] [inst_4 : Algebra R L]
  [IsFractionRing R L], Module.finrank L ↥(PermPaper4Barriers.Smith.fiber (Algebra.algebraMap R L) U) = n
```

[`PermPaper4Barriers.Smith.residue_rank`](PermPaper4Barriers/SmithLattice.lean#L121)

```lean
PermPaper4Barriers.Smith.residue_rank :
∀ {ι R : Type} [inst : CommRing R] [Fintype ι] {U : Submodule R (ι → R)} {n : ℕ}
  (s : Module.Basis.SmithNormalForm U ι n) [inst_2 : IsLocalRing R],
  Module.finrank (IsLocalRing.ResidueField R) ↥(PermPaper4Barriers.Smith.fiber (IsLocalRing.residue R) U) +
      PermPaper4Barriers.Smith.nonunits s =
    n
```

[`PermPaper4Barriers.Smith.recover`](PermPaper4Barriers/SmithLattice.lean#L149)

```lean
PermPaper4Barriers.Smith.recover :
∀ {ι : Type} [Fintype ι] {L : Type} [inst : Field L] (R : Type) [inst_1 : CommRing R] [IsDomain R]
  [inst_3 : Algebra R L] [IsFractionRing R L] (V : Submodule L (ι → L)),
  PermPaper4Barriers.Smith.fiber (Algebra.algebraMap R L) (PermPaper4Barriers.Smith.lattice R V) = V
```

[`PermPaper4Barriers.Smith.saturated`](PermPaper4Barriers/SmithLattice.lean#L172)

```lean
PermPaper4Barriers.Smith.saturated :
∀ {ι R : Type} [inst : CommRing R] {L : Type} [inst_1 : Field L] [inst_2 : Algebra R L] [IsFractionRing R L]
  (V : Submodule L (ι → L)) (x : ι → R) {a : R},
  a ≠ 0 → a • x ∈ PermPaper4Barriers.Smith.lattice R V → x ∈ PermPaper4Barriers.Smith.lattice R V
```

[`PermPaper4Barriers.Smith.saturated_units`](PermPaper4Barriers/SmithLattice.lean#L181)

```lean
PermPaper4Barriers.Smith.saturated_units :
∀ {ι R : Type} [inst : CommRing R] {n : ℕ} [IsDomain R] {L : Type} [inst_2 : Field L] [inst_3 : Algebra R L]
  [IsFractionRing R L] (V : Submodule L (ι → L))
  (t : Module.Basis.SmithNormalForm (PermPaper4Barriers.Smith.lattice R V) ι n) (i : Fin n), IsUnit (t.a i)
```

[`PermPaper4Barriers.Smith.flat_mem`](PermPaper4Barriers/SmithLattice.lean#L200)

```lean
PermPaper4Barriers.Smith.flat_mem :
∀ {ι R : Type} [inst : CommRing R] {L : Type} [inst_1 : Field L] [inst_2 : Algebra R L]
  [inst_3 : IsLocalRing R] (V : Submodule L (ι → L)) (y : ι → IsLocalRing.ResidueField R),
  y ∈ PermPaper4Barriers.Smith.flat R V ↔
    ∃ x ∈ PermPaper4Barriers.Smith.lattice R V, ⇑(IsLocalRing.residue R) ∘ x = y
```

[`PermPaper4Barriers.Smith.flat_rank`](PermPaper4Barriers/SmithLattice.lean#L222)

```lean
PermPaper4Barriers.Smith.flat_rank :
∀ {ι : Type} [Fintype ι] {L : Type} [inst : Field L] (R : Type) [inst_1 : CommRing R] [IsDomain R]
  [inst_3 : IsLocalRing R] [IsPrincipalIdealRing R] [inst_5 : Algebra R L] [IsFractionRing R L]
  (V : Submodule L (ι → L)),
  Module.finrank (IsLocalRing.ResidueField R) ↥(PermPaper4Barriers.Smith.flat R V) = Module.finrank L ↥V
```

</details>

<details>
<summary>PermPaper4Barriers.SmithMatching · 10 条源码定理 · 31 个内核声明</summary>

[`PermPaper4Barriers.Smith.word_at`](PermPaper4Barriers/SmithMatching.lean#L21)

```lean
PermPaper4Barriers.Smith.word_at :
∀ {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (i j : Fin n),
  (PermPaper4Barriers.Smith.word s p) (i, j) = if i ∈ s ∧ p i = j then 1 else 0
```

[`PermPaper4Barriers.Smith.word_degree`](PermPaper4Barriers/SmithMatching.lean#L32)

```lean
PermPaper4Barriers.Smith.word_degree :
∀ {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)),
  Finsupp.degree (PermPaper4Barriers.Smith.word s p) = s.card
```

[`PermPaper4Barriers.Smith.recover_word`](PermPaper4Barriers/SmithMatching.lean#L35)

```lean
PermPaper4Barriers.Smith.recover_word :
∀ {n : ℕ} {s t : Finset (Fin n)} {p q : Equiv.Perm (Fin n)},
  PermPaper4Barriers.Smith.word s p = PermPaper4Barriers.Smith.word t q →
    s = t ∧ (∀ i ∈ s, p i = q i) ∧ Finset.map (Equiv.toEmbedding p) s = Finset.map (Equiv.toEmbedding q) t
```

[`PermPaper4Barriers.Smith.matching_product`](PermPaper4Barriers/SmithMatching.lean#L49)

```lean
PermPaper4Barriers.Smith.matching_product :
∀ {n : ℕ} {K : Type} [inst : CommRing K] (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)),
  ∏ i ∈ s, MvPolynomial.X (i, p i) = (MvPolynomial.monomial (PermPaper4Barriers.Smith.word s p)) 1
```

[`PermPaper4Barriers.Smith.side_card`](PermPaper4Barriers/SmithMatching.lean#L69)

```lean
PermPaper4Barriers.Smith.side_card :
∀ {n j : ℕ} (s : PermPaper4Barriers.Smith.Side n j), (↑s).card = j
```

[`PermPaper4Barriers.Smith.match_perm`](PermPaper4Barriers/SmithMatching.lean#L74)

```lean
PermPaper4Barriers.Smith.match_perm :
∀ {n j : ℕ} (u : PermPaper4Barriers.Smith.Minor n j),
  Finset.map (Equiv.toEmbedding (PermPaper4Barriers.Smith.matchingPerm u)) ↑u.1 = ↑u.2
```

[`PermPaper4Barriers.Smith.split_word`](PermPaper4Barriers/SmithMatching.lean#L94)

```lean
PermPaper4Barriers.Smith.split_word :
∀ {n : ℕ} {d e : PermPaper4Barriers.Smith.Cell n →₀ ℕ} (p : Equiv.Perm (Fin n)),
  d + e = PermPaper4Barriers.Smith.word Finset.univ p →
    ∃ s, e = PermPaper4Barriers.Smith.word s p ∧ d = PermPaper4Barriers.Smith.word (Finset.univ \ s) p
```

[`PermPaper4Barriers.Smith.splice`](PermPaper4Barriers/SmithMatching.lean#L123)

```lean
PermPaper4Barriers.Smith.splice :
∀ {n : ℕ} (s : Finset (Fin n)) (p q : Equiv.Perm (Fin n)),
  Finset.map (Equiv.toEmbedding p) s = Finset.map (Equiv.toEmbedding q) s →
    PermPaper4Barriers.Smith.complete (PermPaper4Barriers.Smith.word (Finset.univ \ s) p)
      (PermPaper4Barriers.Smith.word s q)
```

[`PermPaper4Barriers.Smith.complete_iff`](PermPaper4Barriers/SmithMatching.lean#L147)

```lean
PermPaper4Barriers.Smith.complete_iff :
∀ {n j : ℕ} (u : PermPaper4Barriers.Smith.Minor n j) (p : Equiv.Perm (Fin n)),
  Finset.map (Equiv.toEmbedding p) ↑u.1 = ↑u.2 →
    ∀ (e : PermPaper4Barriers.Smith.Mono n j),
      PermPaper4Barriers.Smith.complete (PermPaper4Barriers.Smith.word (Finset.univ \ ↑u.1) p) ↑e ↔
        e ∈ (PermPaper4Barriers.Smith.minors n j).supp u
```

[`PermPaper4Barriers.Smith.row_shape`](PermPaper4Barriers/SmithMatching.lean#L165)

```lean
PermPaper4Barriers.Smith.row_shape :
∀ {n j : ℕ} (d : PermPaper4Barriers.Smith.Cell n →₀ ℕ) (e : PermPaper4Barriers.Smith.Mono n j),
  PermPaper4Barriers.Smith.complete d ↑e →
    ∃ u,
      ∀ (a : PermPaper4Barriers.Smith.Mono n j),
        PermPaper4Barriers.Smith.complete d ↑a ↔ a ∈ (PermPaper4Barriers.Smith.minors n j).supp u
```

</details>

<details>
<summary>PermPaper4Barriers.SmithPartials · 9 条源码定理 · 17 个内核声明</summary>

[`PermPaper4Barriers.Smith.order_cons`](PermPaper4Barriers/SmithPartials.lean#L15)

```lean
PermPaper4Barriers.Smith.order_cons :
∀ {n : ℕ} (x : PermPaper4Barriers.Smith.Cell n) (xs : List (PermPaper4Barriers.Smith.Cell n)),
  PermPaper4Barriers.Smith.order (x :: xs) = PermPaper4Barriers.Smith.order xs + Finsupp.single x 1
```

[`PermPaper4Barriers.Smith.order_degree`](PermPaper4Barriers/SmithPartials.lean#L18)

```lean
PermPaper4Barriers.Smith.order_degree :
∀ {n : ℕ} (xs : List (PermPaper4Barriers.Smith.Cell n)),
  Finsupp.degree (PermPaper4Barriers.Smith.order xs) = xs.length
```

[`PermPaper4Barriers.Smith.order_onto`](PermPaper4Barriers/SmithPartials.lean#L23)

```lean
PermPaper4Barriers.Smith.order_onto :
∀ {n : ℕ} (d : PermPaper4Barriers.Smith.Cell n →₀ ℕ), ∃ xs, PermPaper4Barriers.Smith.order xs = d
```

[`PermPaper4Barriers.Smith.partials_cons`](PermPaper4Barriers/SmithPartials.lean#L37)

```lean
PermPaper4Barriers.Smith.partials_cons :
∀ {n : ℕ} {K : Type} [inst : CommRing K] (F : MvPolynomial (PermPaper4Barriers.Smith.Cell n) K)
  (x : PermPaper4Barriers.Smith.Cell n) (xs : List (PermPaper4Barriers.Smith.Cell n)),
  PermPaper4Barriers.Smith.partials F (x :: xs) =
    (MvPolynomial.pderiv x) (PermPaper4Barriers.Smith.partials F xs)
```

[`PermPaper4Barriers.Smith.full_coeff`](PermPaper4Barriers/SmithPartials.lean#L48)

```lean
PermPaper4Barriers.Smith.full_coeff :
∀ {n : ℕ} (K : Type) [inst : CommRing K] (e : PermPaper4Barriers.Smith.Cell n →₀ ℕ),
  (PermPaper4Barriers.Smith.integralPermanent n K).coeff e =
    if PermPaper4Barriers.Smith.complete 0 e then 1 else 0
```

[`PermPaper4Barriers.Smith.partial_coeff`](PermPaper4Barriers/SmithPartials.lean#L69)

```lean
PermPaper4Barriers.Smith.partial_coeff :
∀ {n : ℕ} (K : Type) [inst : CommRing K] (xs : List (PermPaper4Barriers.Smith.Cell n))
  (e : PermPaper4Barriers.Smith.Cell n →₀ ℕ),
  (PermPaper4Barriers.Smith.partials (PermPaper4Barriers.Smith.integralPermanent n K) xs).coeff e =
    if PermPaper4Barriers.Smith.complete (PermPaper4Barriers.Smith.order xs) e then 1 else 0
```

[`PermPaper4Barriers.Smith.integral_space`](PermPaper4Barriers/SmithPartials.lean#L94)

```lean
PermPaper4Barriers.Smith.integral_space :
∀ (K : Type) [inst : CommRing K] (n j : ℕ),
  PermPaper4Barriers.Smith.derivativeSpace j (PermPaper4Barriers.Smith.integralPermanent n K) =
    (PermPaper4Barriers.Smith.minors n j).space K
```

[`PermPaper4Barriers.Smith.permanent_row`](PermPaper4Barriers/SmithPartials.lean#L122)

```lean
PermPaper4Barriers.Smith.permanent_row :
∀ (K : Type) [inst : Field K] (n : ℕ),
  PermPaper4Barriers.Band.permanent K n = ∑ p, ∏ i, MvPolynomial.X (i, p i)
```

[`PermPaper4Barriers.Smith.permanent_space`](PermPaper4Barriers/SmithPartials.lean#L131)

```lean
PermPaper4Barriers.Smith.permanent_space :
∀ (K : Type) [inst : Field K] (n j : ℕ),
  PermPaper4Barriers.Smith.derivativeSpace j (PermPaper4Barriers.Band.permanent K n) =
    (PermPaper4Barriers.Smith.minors n j).space K
```

</details>

<details>
<summary>PermPaper4Barriers.SmithPhysical · 14 条源码定理 · 35 个内核声明</summary>

[`PermPaper4Barriers.Smith.c_coverage`](PermPaper4Barriers/SmithPhysical.lean#L18)

```lean
PermPaper4Barriers.Smith.c_coverage :
∀ {n j : ℕ} {K : Type} [inst : Field K] (V : Submodule K (PermPaper4Barriers.Smith.Mono n j → K)),
  PermPaper4Barriers.Smith.c ((PermPaper4Barriers.Smith.minors n j).projection K) V =
    PermPaper4Barriers.Smith.coverage V
```

[`PermPaper4Barriers.Smith.k_excess`](PermPaper4Barriers/SmithPhysical.lean#L22)

```lean
PermPaper4Barriers.Smith.k_excess :
∀ {n j : ℕ} {K : Type} [inst : Field K] (V : Submodule K (PermPaper4Barriers.Smith.Mono n j → K)),
  PermPaper4Barriers.Smith.k ((PermPaper4Barriers.Smith.minors n j).projection K) V =
    PermPaper4Barriers.Smith.excess V
```

[`PermPaper4Barriers.Smith.batch_empty`](PermPaper4Barriers/SmithPhysical.lean#L42)

```lean
PermPaper4Barriers.Smith.batch_empty :
∀ {n : ℕ} {L α : Type} [inst : Field L] (j : ℕ) (F : α → Fin n × PermPaper4Barriers.Smith.Cell n → L),
  PermPaper4Barriers.Smith.batch j F ∅ = ⊥
```

[`PermPaper4Barriers.Smith.physical_jump`](PermPaper4Barriers/SmithPhysical.lean#L53)

```lean
PermPaper4Barriers.Smith.physical_jump :
∀ {n j : ℕ} (R : Type) {L : Type} [inst : CommRing R] [inst_1 : IsDomain R]
  [inst_2 : IsDiscreteValuationRing R] [inst_3 : Field L] [inst_4 : Algebra R L] [IsFractionRing R L]
  (V : Submodule L (PermPaper4Barriers.Smith.Mono n j → L)),
  PermPaper4Barriers.Smith.z (PermPaper4Barriers.Smith.flat R V) = PermPaper4Barriers.Smith.z V ∧
    PermPaper4Barriers.Smith.coverage (PermPaper4Barriers.Smith.flat R V) =
        PermPaper4Barriers.Smith.coverage V + PermPaper4Barriers.Smith.loss R V ∧
      PermPaper4Barriers.Smith.excess (PermPaper4Barriers.Smith.flat R V) +
            PermPaper4Barriers.Smith.loss R V =
          PermPaper4Barriers.Smith.excess V ∧
        PermPaper4Barriers.Smith.excess (PermPaper4Barriers.Smith.flat R V) =
          PermPaper4Barriers.Smith.excess V - PermPaper4Barriers.Smith.loss R V
```

[`PermPaper4Barriers.Smith.batch_jump`](PermPaper4Barriers/SmithPhysical.lean#L62)

```lean
PermPaper4Barriers.Smith.batch_jump :
∀ {n : ℕ} (R : Type) {L α : Type} [inst : CommRing R] [inst_1 : IsDomain R]
  [inst_2 : IsDiscreteValuationRing R] [inst_3 : Field L] [inst_4 : Algebra R L] [IsFractionRing R L] (j : ℕ)
  (F : α → Fin n × PermPaper4Barriers.Smith.Cell n → L) (S : Finset α),
  have V := PermPaper4Barriers.Smith.batch j F S;
  PermPaper4Barriers.Smith.z (PermPaper4Barriers.Smith.flat R V) = PermPaper4Barriers.Smith.z V ∧
    PermPaper4Barriers.Smith.coverage (PermPaper4Barriers.Smith.flat R V) =
        PermPaper4Barriers.Smith.coverage V + PermPaper4Barriers.Smith.loss R V ∧
      PermPaper4Barriers.Smith.excess (PermPaper4Barriers.Smith.flat R V) +
            PermPaper4Barriers.Smith.loss R V =
          PermPaper4Barriers.Smith.excess V ∧
        PermPaper4Barriers.Smith.excess (PermPaper4Barriers.Smith.flat R V) =
          PermPaper4Barriers.Smith.excess V - PermPaper4Barriers.Smith.loss R V
```

[`PermPaper4Barriers.Smith.batch_increments`](PermPaper4Barriers/SmithPhysical.lean#L70)

```lean
PermPaper4Barriers.Smith.batch_increments :
∀ {n : ℕ} (R : Type) {L α : Type} [inst : CommRing R] [inst_1 : IsDomain R]
  [inst_2 : IsDiscreteValuationRing R] [inst_3 : Field L] [inst_4 : Algebra R L] [IsFractionRing R L] (j : ℕ)
  (F : α → Fin n × PermPaper4Barriers.Smith.Cell n → L) (S T : Finset α),
  have A := PermPaper4Barriers.Smith.batch j F S;
  have B := PermPaper4Barriers.Smith.batch j F T;
  PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.z (PermPaper4Barriers.Smith.flat R A)
        (PermPaper4Barriers.Smith.flat R B) =
      PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.z A B ∧
    PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.coverage (PermPaper4Barriers.Smith.flat R A)
          (PermPaper4Barriers.Smith.flat R B) =
        PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.coverage A B +
          PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.loss R) A B ∧
      PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.excess (PermPaper4Barriers.Smith.flat R A)
          (PermPaper4Barriers.Smith.flat R B) =
        PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.excess A B -
          PermPaper4Barriers.Smith.diff (PermPaper4Barriers.Smith.loss R) A B
```

[`PermPaper4Barriers.Smith.batch_prefix_iff`](PermPaper4Barriers/SmithPhysical.lean#L83)

```lean
PermPaper4Barriers.Smith.batch_prefix_iff :
∀ {n : ℕ} (R : Type) {L α : Type} [inst : CommRing R] [inst_1 : IsDomain R]
  [inst_2 : IsDiscreteValuationRing R] [inst_3 : Field L] [inst_4 : Algebra R L] [IsFractionRing R L] (j : ℕ)
  (F : α → Fin n × PermPaper4Barriers.Smith.Cell n → L) (S : ℕ → Finset α),
  S 0 = ∅ →
    ∀ (m : ℕ),
      have V := fun i => PermPaper4Barriers.Smith.batch j F (S i);
      (∀ i < m,
          PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.coverage
                (PermPaper4Barriers.Smith.flat R (V i)) (PermPaper4Barriers.Smith.flat R (V (i + 1))) =
              PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.coverage (V i) (V (i + 1)) ∧
            PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.excess
                (PermPaper4Barriers.Smith.flat R (V i)) (PermPaper4Barriers.Smith.flat R (V (i + 1))) =
              PermPaper4Barriers.Smith.diff PermPaper4Barriers.Smith.excess (V i) (V (i + 1))) ↔
        ∀ i ≤ m, PermPaper4Barriers.Smith.loss R (V i) = 0
```

[`PermPaper4Barriers.Smith.image_surjective`](PermPaper4Barriers/SmithPhysical.lean#L105)

```lean
PermPaper4Barriers.Smith.image_surjective :
∀ {ι κ : Type} [inst : Fintype ι] {R L : Type} [inst_1 : CommRing R] [inst_2 : Field L] [inst_3 : Algebra R L]
  (P : Matrix κ ι R) (V : Submodule L (ι → L)), Function.Surjective ⇑(PermPaper4Barriers.Smith.ontoImage P V)
```

[`PermPaper4Barriers.Smith.source_split`](PermPaper4Barriers/SmithPhysical.lean#L111)

```lean
PermPaper4Barriers.Smith.source_split :
∀ {R : Type} [inst : CommRing R] {X Y : Type} [inst_1 : AddCommGroup X] [inst_2 : _root_.Module R X]
  [inst_3 : AddCommGroup Y] [inst_4 : _root_.Module R Y] [Module.Free R Y] (f : X →ₗ[R] Y),
  Function.Surjective ⇑f → ∃ u, ∀ (x : X), (u x).1 = f x
```

[`PermPaper4Barriers.Smith.source_diagonal`](PermPaper4Barriers/SmithPhysical.lean#L137)

```lean
PermPaper4Barriers.Smith.source_diagonal :
∀ {ι κ : Type} [inst : Fintype ι] {m : ℕ} {R L : Type} [inst_1 : CommRing R] [inst_2 : Field L]
  [inst_3 : Algebra R L] (P : Matrix κ ι R) (V : Submodule L (ι → L))
  (s : Module.Basis.SmithNormalForm (PermPaper4Barriers.Smith.projected P V) κ m),
  ∃ u,
    ∀ (x : ↥(PermPaper4Barriers.Smith.lattice R V)), P.mulVecLin ↑x = ∑ i, ((u x).1 i * s.a i) • s.bM (s.f i)
```

[`PermPaper4Barriers.Smith.diagonal_powers`](PermPaper4Barriers/SmithPhysical.lean#L153)

```lean
PermPaper4Barriers.Smith.diagonal_powers :
∀ {κ : Type} {m : ℕ} {R : Type} [inst : CommRing R] [inst_1 : IsDomain R] [inst_2 : IsDiscreteValuationRing R]
  {U : Submodule R (κ → R)} (s : Module.Basis.SmithNormalForm U κ m) {t : R},
  Ideal.span {t} = IsLocalRing.maximalIdeal R →
    ∃ e u,
      (∀ (i : Fin m), s.a i = ↑(u i) * t ^ e i) ∧
        PermPaper4Barriers.Smith.nonunits s = Nat.card { i // 0 < e i }
```

[`PermPaper4Barriers.Smith.partials_degree`](PermPaper4Barriers/SmithPhysical.lean#L176)

```lean
PermPaper4Barriers.Smith.partials_degree :
∀ {n : ℕ} {R : Type} [inst : CommRing R] {F : MvPolynomial (PermPaper4Barriers.Smith.Cell n) R},
  F.IsHomogeneous n →
    ∀ (xs : List (PermPaper4Barriers.Smith.Cell n)),
      (PermPaper4Barriers.Smith.partials F xs).IsHomogeneous (n - xs.length)
```

[`PermPaper4Barriers.Smith.coefficient_bijective`](PermPaper4Barriers/SmithPhysical.lean#L192)

```lean
PermPaper4Barriers.Smith.coefficient_bijective :
∀ (R : Type) [inst : CommRing R] (n j : ℕ), Function.Bijective ⇑(PermPaper4Barriers.Smith.coefficients R n j)
```

[`PermPaper4Barriers.Smith.quotient_apply`](PermPaper4Barriers/SmithPhysical.lean#L220)

```lean
PermPaper4Barriers.Smith.quotient_apply :
∀ {n j : ℕ} {R : Type} [inst : CommRing R] (x : PermPaper4Barriers.Smith.Mono n j → R),
  (PermPaper4Barriers.Smith.integralQuotient R n j)
      ((PermPaper4Barriers.Smith.derivativeSpace j (PermPaper4Barriers.Smith.integralPermanent n R)).mkQ x) =
    ((PermPaper4Barriers.Smith.minors n j).projection R).mulVecLin x
```

</details>

<details>
<summary>PermPaper4Barriers.SmithProjection · 4 条源码定理 · 35 个内核声明</summary>

[`PermPaper4Barriers.Smith.Blocks.base_change`](PermPaper4Barriers/SmithProjection.lean#L35)

```lean
PermPaper4Barriers.Smith.Blocks.base_change :
∀ {ι α R K : Type} [inst : Fintype α] [inst_1 : CommRing R] [inst_2 : CommRing K]
  (A : PermPaper4Barriers.Smith.Blocks ι α) (φ : R →+* K), (A.projection R).map ⇑φ = A.projection K
```

[`PermPaper4Barriers.Smith.Blocks.projection_apply`](PermPaper4Barriers/SmithProjection.lean#L39)

```lean
PermPaper4Barriers.Smith.Blocks.projection_apply :
∀ {ι α R : Type} [inst : Fintype ι] [inst_1 : Fintype α] [inst_2 : CommRing R]
  (A : PermPaper4Barriers.Smith.Blocks ι α) (x : ι → R) (i : A.Tail),
  (A.projection R).mulVecLin x i = x ↑i - ∑ j, x (A.pivot j) * A.indicator R j ↑i
```

[`PermPaper4Barriers.Smith.Blocks.kernel`](PermPaper4Barriers/SmithProjection.lean#L47)

```lean
PermPaper4Barriers.Smith.Blocks.kernel :
∀ {ι α : Type} [inst : Fintype ι] [inst_1 : Fintype α] (A : PermPaper4Barriers.Smith.Blocks ι α) (R : Type)
  [inst_2 : CommRing R], (A.projection R).mulVecLin.ker = A.space R
```

[`PermPaper4Barriers.Smith.Blocks.onto`](PermPaper4Barriers/SmithProjection.lean#L72)

```lean
PermPaper4Barriers.Smith.Blocks.onto :
∀ {ι α : Type} [inst : Fintype ι] [inst_1 : Fintype α] (A : PermPaper4Barriers.Smith.Blocks ι α) (R : Type)
  [inst_2 : CommRing R], Function.Surjective ⇑(A.projection R).mulVecLin
```

</details>


### 定理 7　两条曲线与完备化

<details>
<summary>PermPaper4Barriers.CurveB · 35 条源码定理 · 86 个内核声明</summary>

[`PermPaper4Barriers.Curve.mask_value`](PermPaper4Barriers/CurveB.lean#L31)

```lean
PermPaper4Barriers.Curve.mask_value :
∀ {n : ℕ} (a : PermPaper4Barriers.Curve.Masks n),
  PermPaper4Barriers.Curve.signMask ((PermPaper4Barriers.Curve.masks n).symm a) = ↑a
```

[`PermPaper4Barriers.Curve.exp_lt`](PermPaper4Barriers/CurveB.lean#L34)

```lean
PermPaper4Barriers.Curve.exp_lt :
∀ {n : ℕ} (i : Fin n), PermPaper4Barriers.Curve.curveAExp n i < PermPaper4Barriers.Curve.glynnG n
```

[`PermPaper4Barriers.Curve.revBlock_zero`](PermPaper4Barriers/CurveB.lean#L52)

```lean
PermPaper4Barriers.Curve.revBlock_zero :
∀ {n : ℕ} (K : Type) [inst : Field K] (J : Finset (Fin n))
  (w : PermPaper4Barriers.Curve.Masks n → ↥J → Fin n),
  (Polynomial.evalRingHom 0).mapMatrix (PermPaper4Barriers.Curve.revBlock K J w) =
    PermPaper4Barriers.Curve.curveBVandermondeMatrix K J w
```

[`PermPaper4Barriers.Curve.rev_scale`](PermPaper4Barriers/CurveB.lean#L78)

```lean
PermPaper4Barriers.Curve.rev_scale :
∀ {n : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n) (c i : Fin n),
  RatFunc.X ^ PermPaper4Barriers.Curve.glynnG n *
      (Polynomial.aeval RatFunc.X⁻¹) (PermPaper4Barriers.Curve.revEntry K a c i) =
    PermPaper4Barriers.Curve.coeffB K a c i
```

[`PermPaper4Barriers.Curve.actual_block_det`](PermPaper4Barriers/CurveB.lean#L88)

```lean
PermPaper4Barriers.Curve.actual_block_det :
∀ {n : ℕ} (K : Type) [inst : Field K] [CharZero K] (J : Finset (Fin n))
  (w : PermPaper4Barriers.Curve.Masks n → ↥J → Fin n),
  Function.Injective w → (PermPaper4Barriers.Curve.blockB K J w).det ≠ 0
```

[`PermPaper4Barriers.Curve.parent`](PermPaper4Barriers/CurveB.lean#L117)

```lean
PermPaper4Barriers.Curve.parent :
∀ {n : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n),
  PermPaper4Barriers.Curve.subproduct K Finset.univ a =
    (MvPolynomial.map (Algebra.algebraMap (Polynomial K) (RatFunc K)))
      (PermPaper4Barriers.Curve.curveBParent K n ((PermPaper4Barriers.Curve.masks n).symm a))
```

[`PermPaper4Barriers.Curve.slot_eval`](PermPaper4Barriers/CurveB.lean#L124)

```lean
PermPaper4Barriers.Curve.slot_eval :
∀ {n : ℕ} (K : Type) [inst : Field K] (J : Finset (Fin n)) (w : ↥J → Fin n)
  (a : PermPaper4Barriers.Curve.Masks n) (c : Fin n),
  (MvPolynomial.eval (PermPaper4Barriers.Curve.test K J w)) (PermPaper4Barriers.Curve.slot K a c) =
    if h : c ∈ J then PermPaper4Barriers.Curve.coeffB K a c (w ⟨c, h⟩) else 0
```

[`PermPaper4Barriers.Curve.eval_subproduct`](PermPaper4Barriers/CurveB.lean#L140)

```lean
PermPaper4Barriers.Curve.eval_subproduct :
∀ {n j : ℕ} (K : Type) [inst : Field K] (J : PermPaper4Barriers.Curve.Columns n j) (w : ↥↑J → Fin n)
  (a : PermPaper4Barriers.Curve.Masks n) (T : PermPaper4Barriers.Curve.Columns n j),
  (MvPolynomial.eval (PermPaper4Barriers.Curve.test K (↑J) w))
      (PermPaper4Barriers.Curve.subproduct K (↑T) a) =
    if T = J then ∏ c, PermPaper4Barriers.Curve.coeffB K a (↑c) (w c) else 0
```

[`PermPaper4Barriers.Curve.independent`](PermPaper4Barriers/CurveB.lean#L153)

```lean
PermPaper4Barriers.Curve.independent :
∀ {n j : ℕ} (K : Type) [inst : Field K] [CharZero K],
  4 ≤ n →
    j = PermPaper4Barriers.Curve.halfR n ∨ j = PermPaper4Barriers.Curve.halfH n →
      LinearIndependent (RatFunc K) fun p => PermPaper4Barriers.Curve.subproduct K (↑p.1) p.2
```

[`PermPaper4Barriers.Curve.card_columns`](PermPaper4Barriers/CurveB.lean#L176)

```lean
PermPaper4Barriers.Curve.card_columns :
∀ (n j : ℕ), Fintype.card (PermPaper4Barriers.Curve.Columns n j) = n.choose j
```

[`PermPaper4Barriers.Curve.generic_rank`](PermPaper4Barriers/CurveB.lean#L183)

```lean
PermPaper4Barriers.Curve.generic_rank :
∀ {n j : ℕ} (K : Type) [inst : Field K] [CharZero K],
  4 ≤ n →
    j = PermPaper4Barriers.Curve.halfR n ∨ j = PermPaper4Barriers.Curve.halfH n →
      Module.finrank (RatFunc K) ↥(PermPaper4Barriers.Curve.layer K n j) =
        PermPaper4Barriers.Curve.glynnG n * PermPaper4Barriers.Curve.centralD n
```

[`PermPaper4Barriers.Curve.generic_scale`](PermPaper4Barriers/CurveB.lean#L202)

```lean
PermPaper4Barriers.Curve.generic_scale :
∀ {σ K : Type} [inst : Field K] (a : Polynomial K) (f : MvPolynomial σ (Polynomial K)),
  PermPaper4Barriers.Curve.generic (a • f) =
    (Algebra.algebraMap (Polynomial K) (RatFunc K)) a • PermPaper4Barriers.Curve.generic f
```

[`PermPaper4Barriers.Curve.residue_scale`](PermPaper4Barriers/CurveB.lean#L206)

```lean
PermPaper4Barriers.Curve.residue_scale :
∀ {σ K : Type} [inst : Field K] (a : Polynomial K) (f : MvPolynomial σ (Polynomial K)),
  PermPaper4Barriers.Curve.residue (a • f) = Polynomial.eval 0 a • PermPaper4Barriers.Curve.residue f
```

[`PermPaper4Barriers.Curve.finite_lattice`](PermPaper4Barriers/CurveB.lean#L231)

```lean
PermPaper4Barriers.Curve.finite_lattice :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))) [Finite σ] {j : ℕ},
  V ≤ MvPolynomial.homogeneousSubmodule σ (RatFunc K) j →
    Module.Finite (Polynomial K) ↥(PermPaper4Barriers.Curve.lattice V)
```

[`PermPaper4Barriers.Curve.residue_kernel`](PermPaper4Barriers/CurveB.lean#L247)

```lean
PermPaper4Barriers.Curve.residue_kernel :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K)))
  (f : ↥(PermPaper4Barriers.Curve.lattice V)),
  PermPaper4Barriers.Curve.residue ↑f = 0 → ∃ g, f = Polynomial.X • g
```

[`PermPaper4Barriers.Curve.special_independent`](PermPaper4Barriers/CurveB.lean#L266)

```lean
PermPaper4Barriers.Curve.special_independent :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))) {d : ℕ}
  (b : Module.Basis (Fin d) (Polynomial K) ↥(PermPaper4Barriers.Curve.lattice V)),
  LinearIndependent K fun i => PermPaper4Barriers.Curve.residue ↑(b i)
```

[`PermPaper4Barriers.Curve.transport_independent`](PermPaper4Barriers/CurveB.lean#L286)

```lean
PermPaper4Barriers.Curve.transport_independent :
∀ {R L E F : Type} [inst : CommRing R] [IsDomain R] [inst_2 : Field L] [inst_3 : Algebra R L]
  [IsFractionRing R L] [inst_5 : AddCommGroup E] [inst_6 : _root_.Module R E] [inst_7 : AddCommGroup F]
  [inst_8 : _root_.Module L F] (φ : E → F),
  Function.Injective φ →
    φ 0 = 0 →
      (∀ (m : ℕ) (f : Fin m → E), φ (∑ i, f i) = ∑ i, φ (f i)) →
        (∀ (a : R) (e : E), φ (a • e) = (Algebra.algebraMap R L) a • φ e) →
          ∀ {d : ℕ} {v : Fin d → E}, LinearIndependent R v → LinearIndependent L fun i => φ (v i)
```

[`PermPaper4Barriers.Curve.generic_inj`](PermPaper4Barriers/CurveB.lean#L313)

```lean
PermPaper4Barriers.Curve.generic_inj :
∀ {σ K : Type} [inst : Field K], Function.Injective PermPaper4Barriers.Curve.generic
```

[`PermPaper4Barriers.Curve.genAdd_inj`](PermPaper4Barriers/CurveB.lean#L316)

```lean
PermPaper4Barriers.Curve.genAdd_inj :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))),
  Function.Injective ⇑(PermPaper4Barriers.Curve.genAdd V)
```

[`PermPaper4Barriers.Curve.genAdd_scale`](PermPaper4Barriers/CurveB.lean#L319)

```lean
PermPaper4Barriers.Curve.genAdd_scale :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))) (a : Polynomial K)
  (f : ↥(PermPaper4Barriers.Curve.lattice V)),
  (PermPaper4Barriers.Curve.genAdd V) (a • f) =
    (Algebra.algebraMap (Polynomial K) (RatFunc K)) a • (PermPaper4Barriers.Curve.genAdd V) f
```

[`PermPaper4Barriers.Curve.generic_independent`](PermPaper4Barriers/CurveB.lean#L323)

```lean
PermPaper4Barriers.Curve.generic_independent :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))) {d : ℕ}
  (b : Module.Basis (Fin d) (Polynomial K) ↥(PermPaper4Barriers.Curve.lattice V)),
  LinearIndependent (RatFunc K) fun i => PermPaper4Barriers.Curve.generic ↑(b i)
```

[`PermPaper4Barriers.Curve.special_basis`](PermPaper4Barriers/CurveB.lean#L335)

```lean
PermPaper4Barriers.Curve.special_basis :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))) {d : ℕ}
  (b : Module.Basis (Fin d) (Polynomial K) ↥(PermPaper4Barriers.Curve.lattice V)),
  PermPaper4Barriers.Curve.special V =
    Submodule.span K (Set.range fun i => PermPaper4Barriers.Curve.residue ↑(b i))
```

[`PermPaper4Barriers.Curve.generic_basis`](PermPaper4Barriers/CurveB.lean#L352)

```lean
PermPaper4Barriers.Curve.generic_basis :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))) {d : ℕ}
  (b : Module.Basis (Fin d) (Polynomial K) ↥(PermPaper4Barriers.Curve.lattice V)),
  Submodule.span (RatFunc K) (Set.range fun f => PermPaper4Barriers.Curve.generic ↑f) =
    Submodule.span (RatFunc K) (Set.range fun i => PermPaper4Barriers.Curve.generic ↑(b i))
```

[`PermPaper4Barriers.Curve.saturated_rank`](PermPaper4Barriers/CurveB.lean#L370)

```lean
PermPaper4Barriers.Curve.saturated_rank :
∀ {σ K : Type} [inst : Field K] (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K))) [Finite σ] {j : ℕ},
  V ≤ MvPolynomial.homogeneousSubmodule σ (RatFunc K) j →
    V = Submodule.span (RatFunc K) (Set.range fun f => PermPaper4Barriers.Curve.generic ↑f) →
      Module.finrank K ↥(PermPaper4Barriers.Curve.special V) = Module.finrank (RatFunc K) ↥V
```

[`PermPaper4Barriers.Curve.slot_formula`](PermPaper4Barriers/CurveB.lean#L383)

```lean
PermPaper4Barriers.Curve.slot_formula :
∀ {n : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n) (c : Fin n),
  PermPaper4Barriers.Curve.slot K a c =
    ∑ i, MvPolynomial.C (PermPaper4Barriers.Curve.coeffB K a c i) * MvPolynomial.X (i, c)
```

[`PermPaper4Barriers.Curve.layer_homogeneous`](PermPaper4Barriers/CurveB.lean#L389)

```lean
PermPaper4Barriers.Curve.layer_homogeneous :
∀ (K : Type) [inst : Field K] (n j : ℕ),
  PermPaper4Barriers.Curve.layer K n j ≤ MvPolynomial.homogeneousSubmodule (Fin n × Fin n) (RatFunc K) j
```

[`PermPaper4Barriers.Curve.layer_lifts`](PermPaper4Barriers/CurveB.lean#L401)

```lean
PermPaper4Barriers.Curve.layer_lifts :
∀ (K : Type) [inst : Field K] (n j : ℕ),
  PermPaper4Barriers.Curve.layer K n j =
    Submodule.span (RatFunc K) (Set.range fun f => PermPaper4Barriers.Curve.generic ↑f)
```

[`PermPaper4Barriers.Curve.flat_rank`](PermPaper4Barriers/CurveB.lean#L421)

```lean
PermPaper4Barriers.Curve.flat_rank :
∀ {n j : ℕ} (K : Type) [inst : Field K] [CharZero K],
  4 ≤ n →
    j = PermPaper4Barriers.Curve.halfR n ∨ j = PermPaper4Barriers.Curve.halfH n →
      PermPaper4Barriers.Curve.flatZ K n j =
        PermPaper4Barriers.Curve.glynnG n * PermPaper4Barriers.Curve.centralD n
```

[`PermPaper4Barriers.Curve.parent_rank`](PermPaper4Barriers/CurveB.lean#L428)

```lean
PermPaper4Barriers.Curve.parent_rank :
∀ {n : ℕ} (K : Type) [inst : Field K] [CharZero K],
  4 ≤ n →
    ∀ (a : PermPaper4Barriers.Curve.Masks n),
      PermPaper4Barriers.Curve.parentH K n (PermPaper4Barriers.Curve.halfR n) a =
        PermPaper4Barriers.Curve.centralD n
```

[`PermPaper4Barriers.Curve.curveB_negative`](PermPaper4Barriers/CurveB.lean#L438)

```lean
PermPaper4Barriers.Curve.curveB_negative :
∀ {n : ℕ} (K : Type) [inst : Field K] [CharZero K],
  4 ≤ n →
    PermPaper4Barriers.Curve.flatDefect K n = PermPaper4Barriers.Curve.centralFlatSlack n ∧
      PermPaper4Barriers.Curve.flatDefect K n < 0
```

[`PermPaper4Barriers.Curve.slot_derivative`](PermPaper4Barriers/CurveB.lean#L449)

```lean
PermPaper4Barriers.Curve.slot_derivative :
∀ {n : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n) (i c d : Fin n),
  (MvPolynomial.pderiv (i, c)) (PermPaper4Barriers.Curve.slot K a d) =
    if c = d then MvPolynomial.C (PermPaper4Barriers.Curve.coeffB K a c i) else 0
```

[`PermPaper4Barriers.Curve.subproduct_derivative`](PermPaper4Barriers/CurveB.lean#L462)

```lean
PermPaper4Barriers.Curve.subproduct_derivative :
∀ {n : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n) (i c : Fin n)
  (J : Finset (Fin n)),
  (MvPolynomial.pderiv (i, c)) (PermPaper4Barriers.Curve.subproduct K J a) =
    if c ∈ J then
      MvPolynomial.C (PermPaper4Barriers.Curve.coeffB K a c i) *
        PermPaper4Barriers.Curve.subproduct K (J.erase c) a
    else 0
```

[`PermPaper4Barriers.Curve.row_zero_nonzero`](PermPaper4Barriers/CurveB.lean#L478)

```lean
PermPaper4Barriers.Curve.row_zero_nonzero :
∀ {n : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n) (c : Fin n) (hn : 0 < n),
  PermPaper4Barriers.Curve.coeffB K a c ⟨0, hn⟩ ≠ 0
```

[`PermPaper4Barriers.Curve.derivative_layer`](PermPaper4Barriers/CurveB.lean#L492)

```lean
PermPaper4Barriers.Curve.derivative_layer :
∀ {n j : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n),
  j < n →
    Submodule.span (RatFunc K)
        (Set.range fun p => (MvPolynomial.pderiv p.2) (PermPaper4Barriers.Curve.subproduct K (↑p.1) a)) =
      PermPaper4Barriers.Curve.parentSpace K a j
```

[`PermPaper4Barriers.Curve.parentSpace_top`](PermPaper4Barriers/CurveB.lean#L521)

```lean
PermPaper4Barriers.Curve.parentSpace_top :
∀ {n : ℕ} (K : Type) [inst : Field K] (a : PermPaper4Barriers.Curve.Masks n),
  PermPaper4Barriers.Curve.parentSpace K a n =
    RatFunc K ∙
      (MvPolynomial.map (Algebra.algebraMap (Polynomial K) (RatFunc K)))
        (PermPaper4Barriers.Curve.curveBParent K n ((PermPaper4Barriers.Curve.masks n).symm a))
```

</details>

<details>
<summary>PermPaper4Barriers.CurveBatch · 6 条源码定理 · 34 个内核声明</summary>

[`PermPaper4Barriers.CurveA.pick_prod`](PermPaper4Barriers/CurveBatch.lean#L29)

```lean
PermPaper4Barriers.CurveA.pick_prod :
∀ {n : ℕ} {M : Type} [inst : CommMonoid M] (J : PermPaper4Barriers.Curve.Columns n 3) (f : Fin n → M),
  ∏ i ∈ ↑J, f i =
    f (PermPaper4Barriers.CurveA.pick J).a * f (PermPaper4Barriers.CurveA.pick J).b *
      f (PermPaper4Barriers.CurveA.pick J).c
```

[`PermPaper4Barriers.CurveA.include_space`](PermPaper4Barriers/CurveBatch.lean#L40)

```lean
PermPaper4Barriers.CurveA.include_space :
∀ {n : ℕ} (K : Type) [inst : Field K] {j : ℕ} {S T : Finset (PermPaper4Barriers.Curve.Signs n)},
  S ⊆ T → PermPaper4Barriers.CurveA.space K j S ≤ PermPaper4Barriers.CurveA.space K j T
```

[`PermPaper4Barriers.CurveA.include_limit`](PermPaper4Barriers/CurveBatch.lean#L46)

```lean
PermPaper4Barriers.CurveA.include_limit :
∀ {n : ℕ} (K : Type) [inst : Field K] {j : ℕ} {S T : Finset (PermPaper4Barriers.Curve.Signs n)},
  S ⊆ T → PermPaper4Barriers.CurveA.limit K j S ≤ PermPaper4Barriers.CurveA.limit K j T
```

[`PermPaper4Barriers.CurveA.homogeneous`](PermPaper4Barriers/CurveBatch.lean#L52)

```lean
PermPaper4Barriers.CurveA.homogeneous :
∀ {n : ℕ} (K : Type) [inst : Field K] (j : ℕ) (S : Finset (PermPaper4Barriers.Curve.Signs n)),
  PermPaper4Barriers.CurveA.space K j S ≤ MvPolynomial.homogeneousSubmodule (Fin n × Fin n) (RatFunc K) j
```

[`PermPaper4Barriers.CurveA.limit_finite`](PermPaper4Barriers/CurveBatch.lean#L67)

```lean
PermPaper4Barriers.CurveA.limit_finite :
∀ {n : ℕ} (K : Type) [inst : Field K] (j : ℕ) (S : Finset (PermPaper4Barriers.Curve.Signs n)),
  FiniteDimensional K ↥(PermPaper4Barriers.CurveA.limit K j S)
```

[`PermPaper4Barriers.CurveA.cap`](PermPaper4Barriers/CurveBatch.lean#L73)

```lean
PermPaper4Barriers.CurveA.cap :
∀ {n : ℕ} (K : Type) [inst : Field K] (j : ℕ) (S : Finset (PermPaper4Barriers.Curve.Signs n)),
  Module.finrank K ↥(PermPaper4Barriers.CurveA.limit K j S) ≤
    Fintype.card (PermPaper4Barriers.Curve.Columns n j) * S.card
```

</details>

<details>
<summary>PermPaper4Barriers.CurveCompletion · 15 条源码定理 · 38 个内核声明</summary>

[`PermPaper4Barriers.Completion.fraction_complete`](PermPaper4Barriers/CurveCompletion.lean#L23)

```lean
PermPaper4Barriers.Completion.fraction_complete :
∀ {K : Type} [inst : Field K] {n : ℕ} (f : MvPolynomial (PermPaper4Barriers.Smith.Cell n) (Polynomial K)),
  PermPaper4Barriers.Completion.fraction (PermPaper4Barriers.Completion.complete f) =
    PermPaper4Barriers.CurveA.laurent K (PermPaper4Barriers.Curve.generic f)
```

[`PermPaper4Barriers.Completion.reduce_complete`](PermPaper4Barriers/CurveCompletion.lean#L32)

```lean
PermPaper4Barriers.Completion.reduce_complete :
∀ {K : Type} [inst : Field K] {n : ℕ} (f : MvPolynomial (PermPaper4Barriers.Smith.Cell n) (Polynomial K)),
  PermPaper4Barriers.Completion.reduce (PermPaper4Barriers.Completion.complete f) =
    PermPaper4Barriers.Curve.residue f
```

[`PermPaper4Barriers.Completion.reduce_independent`](PermPaper4Barriers/CurveCompletion.lean#L44)

```lean
PermPaper4Barriers.Completion.reduce_independent :
∀ {K : Type} [inst : Field K] {n d : ℕ} (f : Fin d → PermPaper4Barriers.Completion.PS n K),
  (LinearIndependent K fun i => PermPaper4Barriers.Completion.reduce (f i)) →
    LinearIndependent (PowerSeries K) f
```

[`PermPaper4Barriers.Completion.generic_independent_of_reduce`](PermPaper4Barriers/CurveCompletion.lean#L68)

```lean
PermPaper4Barriers.Completion.generic_independent_of_reduce :
∀ {K : Type} [inst : Field K] {n d : ℕ} (f : Fin d → PermPaper4Barriers.Completion.PS n K),
  (LinearIndependent K fun i => PermPaper4Barriers.Completion.reduce (f i)) →
    LinearIndependent (LaurentSeries K) fun i => PermPaper4Barriers.Completion.fraction (f i)
```

[`PermPaper4Barriers.Completion.extend_mem`](PermPaper4Barriers/CurveCompletion.lean#L84)

```lean
PermPaper4Barriers.Completion.extend_mem :
∀ {K : Type} [inst : Field K] {n : ℕ} {U : Submodule (LaurentSeries K) (PermPaper4Barriers.Completion.LS n K)}
  {V : Submodule (RatFunc K) (PermPaper4Barriers.CurveA.Form n (RatFunc K))}
  {s : Set (PermPaper4Barriers.CurveA.Form n (RatFunc K))},
  V = Submodule.span (RatFunc K) s →
    (∀ p ∈ s, PermPaper4Barriers.CurveA.laurent K p ∈ U) → PermPaper4Barriers.Completion.extension V ≤ U
```

[`PermPaper4Barriers.Completion.extended`](PermPaper4Barriers/CurveCompletion.lean#L104)

```lean
PermPaper4Barriers.Completion.extended :
∀ {K : Type} [inst : Field K] {n : ℕ}
  (V : Submodule (RatFunc K) (PermPaper4Barriers.CurveA.Form n (RatFunc K))) {j : ℕ},
  V ≤ MvPolynomial.homogeneousSubmodule (PermPaper4Barriers.Smith.Cell n) (RatFunc K) j →
    V = Submodule.span (RatFunc K) (Set.range fun f => PermPaper4Barriers.Curve.generic ↑f) →
      PermPaper4Barriers.Completion.specialSeries (PermPaper4Barriers.Completion.extension V) =
        PermPaper4Barriers.Curve.special V
```

[`PermPaper4Barriers.Completion.extension_sum`](PermPaper4Barriers/CurveCompletion.lean#L141)

```lean
PermPaper4Barriers.Completion.extension_sum :
∀ {K : Type} [inst : Field K] {n : ℕ} {ι : Sort u_1}
  (V : ι → Submodule (RatFunc K) (PermPaper4Barriers.CurveA.Form n (RatFunc K))),
  PermPaper4Barriers.Completion.extension (⨆ i, V i) = ⨆ i, PermPaper4Barriers.Completion.extension (V i)
```

[`PermPaper4Barriers.Completion.read_partials`](PermPaper4Barriers/CurveCompletion.lean#L159)

```lean
PermPaper4Barriers.Completion.read_partials :
∀ {K : Type} [inst : Field K] {n : ℕ} (p : PermPaper4Barriers.CurveA.Form n (RatFunc K))
  (xs : List (PermPaper4Barriers.Smith.Cell n)),
  PermPaper4Barriers.CurveA.laurent K (PermPaper4Barriers.Smith.partials p xs) =
    PermPaper4Barriers.Smith.partials (PermPaper4Barriers.CurveA.laurent K p) xs
```

[`PermPaper4Barriers.Completion.extension_derivatives`](PermPaper4Barriers/CurveCompletion.lean#L166)

```lean
PermPaper4Barriers.Completion.extension_derivatives :
∀ {K : Type} [inst : Field K] {n : ℕ} (p : PermPaper4Barriers.CurveA.Form n (RatFunc K)) (j : ℕ),
  PermPaper4Barriers.Completion.extension (PermPaper4Barriers.CurveA.derivatives j p) =
    PermPaper4Barriers.CurveA.derivatives j (PermPaper4Barriers.CurveA.laurent K p)
```

[`PermPaper4Barriers.Completion.curveA_complete`](PermPaper4Barriers/CurveCompletion.lean#L181)

```lean
PermPaper4Barriers.Completion.curveA_complete :
∀ (K : Type) [inst : Field K] {n : ℕ},
  1 ≤ n →
    ∀ {j : ℕ},
      j ≤ n →
        ∀ (S : Finset (PermPaper4Barriers.Curve.Signs n)),
          PermPaper4Barriers.Completion.specialSeries
              (⨆ s ∈ S,
                PermPaper4Barriers.CurveA.derivatives j
                  (PermPaper4Barriers.CurveA.laurent K
                    (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s)))) =
            PermPaper4Barriers.CurveA.limit K j S
```

[`PermPaper4Barriers.Completion.curveB_complete`](PermPaper4Barriers/CurveCompletion.lean#L197)

```lean
PermPaper4Barriers.Completion.curveB_complete :
∀ (K : Type) [inst : Field K] {n : ℕ},
  1 ≤ n →
    ∀ {j : ℕ},
      j ≤ n →
        PermPaper4Barriers.Completion.specialSeries
            (⨆ a,
              PermPaper4Barriers.CurveA.derivatives j
                (PermPaper4Barriers.CurveA.laurent K
                  (PermPaper4Barriers.Curve.generic
                    (PermPaper4Barriers.Curve.curveBParent K n
                      ((PermPaper4Barriers.Curve.masks n).symm a))))) =
          PermPaper4Barriers.Curve.special (PermPaper4Barriers.Curve.layer K n j)
```

[`PermPaper4Barriers.Completion.projectedRank_eq`](PermPaper4Barriers/CurveCompletion.lean#L209)

```lean
PermPaper4Barriers.Completion.projectedRank_eq :
∀ (K : Type) [inst : Field K] {n : ℕ},
  4 ≤ n →
    ∀ (S : Finset (PermPaper4Barriers.Curve.Signs n)),
      PermPaper4Barriers.Completion.projectedRank K S = PermPaper4Barriers.CurveA.kflat K S
```

[`PermPaper4Barriers.Completion.curveA_failure`](PermPaper4Barriers/CurveCompletion.lean#L213)

```lean
PermPaper4Barriers.Completion.curveA_failure :
∀ (K : Type) [inst : Field K] {n : ℕ} [CharZero K],
  4 ≤ n →
    have S := PermPaper4Barriers.CurveA.mid n 3;
    have T := PermPaper4Barriers.CurveA.mid n 7;
    PermPaper4Barriers.Completion.projectedRank K S + PermPaper4Barriers.Completion.projectedRank K T <
        PermPaper4Barriers.Completion.projectedRank K (S ∪ T) +
          PermPaper4Barriers.Completion.projectedRank K (S ∩ T) ∧
      PermPaper4Barriers.Completion.projectedRank K (PermPaper4Barriers.CurveA.small n) = 3 * n.choose 3 ∧
        PermPaper4Barriers.Completion.projectedRank K T = 3 * n.choose 3 ∧
          PermPaper4Barriers.Completion.projectedRank K S = 3 * n.choose 3 ∧
            PermPaper4Barriers.Completion.projectedRank K (PermPaper4Barriers.CurveA.full n) = 4 * n.choose 3
```

[`PermPaper4Barriers.Completion.parent_B`](PermPaper4Barriers/CurveCompletion.lean#L230)

```lean
PermPaper4Barriers.Completion.parent_B :
∀ (K : Type) [inst : Field K] {n : ℕ} [CharZero K],
  4 ≤ n →
    ∀ (a : PermPaper4Barriers.Curve.Masks n),
      Module.finrank (LaurentSeries K)
          ↥(PermPaper4Barriers.CurveA.derivatives (PermPaper4Barriers.Curve.halfR n)
              (PermPaper4Barriers.CurveA.laurent K
                (PermPaper4Barriers.Curve.generic
                  (PermPaper4Barriers.Curve.curveBParent K n ((PermPaper4Barriers.Curve.masks n).symm a))))) =
        PermPaper4Barriers.Curve.centralD n
```

[`PermPaper4Barriers.Completion.curveB_failure`](PermPaper4Barriers/CurveCompletion.lean#L255)

```lean
PermPaper4Barriers.Completion.curveB_failure :
∀ (K : Type) [inst : Field K] {n : ℕ} [CharZero K],
  4 ≤ n →
    (∀ (j : ℕ),
        j = PermPaper4Barriers.Curve.halfR n ∨ j = PermPaper4Barriers.Curve.halfH n →
          Module.finrank K
              ↥(PermPaper4Barriers.Completion.specialSeries (⨆ a, PermPaper4Barriers.Completion.W K n j a)) =
            PermPaper4Barriers.Curve.glynnG n * PermPaper4Barriers.Curve.centralD n) ∧
      PermPaper4Barriers.Completion.defect K n = PermPaper4Barriers.Curve.centralFlatSlack n ∧
        PermPaper4Barriers.Completion.defect K n < 0
```

</details>

<details>
<summary>PermPaper4Barriers.CurveCore · 33 条源码定理 · 175 个内核声明</summary>

[`PermPaper4Barriers.Curve.halfR_add_halfH`](PermPaper4Barriers/CurveCore.lean#L49)

```lean
PermPaper4Barriers.Curve.halfR_add_halfH :
∀ (n : ℕ), PermPaper4Barriers.Curve.halfR n + PermPaper4Barriers.Curve.halfH n = n
```

[`PermPaper4Barriers.Curve.choose_halfH_eq_centralD`](PermPaper4Barriers/CurveCore.lean#L54)

```lean
PermPaper4Barriers.Curve.choose_halfH_eq_centralD :
∀ (n : ℕ), n.choose (PermPaper4Barriers.Curve.halfH n) = PermPaper4Barriers.Curve.centralD n
```

[`PermPaper4Barriers.Curve.choose_two_mul_pred_lt`](PermPaper4Barriers/CurveCore.lean#L59)

```lean
PermPaper4Barriers.Curve.choose_two_mul_pred_lt :
∀ (m : ℕ), 1 ≤ m → (2 * m).choose (m - 1) < (2 * m).choose m
```

[`PermPaper4Barriers.Curve.centralD_lt_glynnG`](PermPaper4Barriers/CurveCore.lean#L72)

```lean
PermPaper4Barriers.Curve.centralD_lt_glynnG :
∀ {n : ℕ}, 3 ≤ n → PermPaper4Barriers.Curve.centralD n < PermPaper4Barriers.Curve.glynnG n
```

[`PermPaper4Barriers.Curve.centralFlatSlack_neg`](PermPaper4Barriers/CurveCore.lean#L119)

```lean
PermPaper4Barriers.Curve.centralFlatSlack_neg :
∀ {n : ℕ}, 4 ≤ n → PermPaper4Barriers.Curve.centralFlatSlack n < 0
```

[`PermPaper4Barriers.Curve.vandermonde_capacity_all_ge4`](PermPaper4Barriers/CurveCore.lean#L129)

```lean
PermPaper4Barriers.Curve.vandermonde_capacity_all_ge4 :
∀ {n : ℕ}, 4 ≤ n → PermPaper4Barriers.Curve.glynnG n ≤ n ^ PermPaper4Barriers.Curve.halfR n
```

[`PermPaper4Barriers.Curve.vandermonde_capacity_fails_at_3`](PermPaper4Barriers/CurveCore.lean#L159)

```lean
PermPaper4Barriers.Curve.vandermonde_capacity_fails_at_3 :
¬PermPaper4Barriers.Curve.glynnG 3 ≤ 3 ^ PermPaper4Barriers.Curve.halfR 3
```

[`PermPaper4Barriers.Curve.subsetMask_mono`](PermPaper4Barriers/CurveCore.lean#L166)

```lean
PermPaper4Barriers.Curve.subsetMask_mono :
∀ {k : ℕ} {S T : Finset (Fin k)},
  S ⊆ T → PermPaper4Barriers.Curve.subsetMask S ≤ PermPaper4Barriers.Curve.subsetMask T
```

[`PermPaper4Barriers.Curve.subsetMask_univ_add_one`](PermPaper4Barriers/CurveCore.lean#L171)

```lean
PermPaper4Barriers.Curve.subsetMask_univ_add_one :
∀ (k : ℕ), PermPaper4Barriers.Curve.subsetMask Finset.univ + 1 = 2 ^ k
```

[`PermPaper4Barriers.Curve.subsetMask_lt_pow`](PermPaper4Barriers/CurveCore.lean#L183)

```lean
PermPaper4Barriers.Curve.subsetMask_lt_pow :
∀ {k : ℕ} (S : Finset (Fin k)), PermPaper4Barriers.Curve.subsetMask S < 2 ^ k
```

[`PermPaper4Barriers.Curve.subsetMask_injective`](PermPaper4Barriers/CurveCore.lean#L190)

```lean
PermPaper4Barriers.Curve.subsetMask_injective :
∀ {k : ℕ}, Function.Injective PermPaper4Barriers.Curve.subsetMask
```

[`PermPaper4Barriers.Curve.finsupp_sum_apply_pt`](PermPaper4Barriers/CurveCore.lean#L273)

```lean
PermPaper4Barriers.Curve.finsupp_sum_apply_pt :
∀ {ι : Type u_1} {α : Type u_2} {M : Type u_3} [inst : AddCommMonoid M] (s : Finset ι) (g : ι → α →₀ M)
  (a : α), (∑ i ∈ s, g i) a = ∑ i ∈ s, (g i) a
```

[`PermPaper4Barriers.Curve.colWordDeg_apply`](PermPaper4Barriers/CurveCore.lean#L282)

```lean
PermPaper4Barriers.Curve.colWordDeg_apply :
∀ {n : ℕ} (r : Fin n → Fin n) (i c : Fin n),
  (PermPaper4Barriers.Curve.colWordDeg r) (i, c) = if r c = i then 1 else 0
```

[`PermPaper4Barriers.Curve.colWordDeg_injective`](PermPaper4Barriers/CurveCore.lean#L293)

```lean
PermPaper4Barriers.Curve.colWordDeg_injective :
∀ {n : ℕ}, Function.Injective PermPaper4Barriers.Curve.colWordDeg
```

[`PermPaper4Barriers.Curve.prod_X_eq_monomial_colWordDeg`](PermPaper4Barriers/CurveCore.lean#L305)

```lean
PermPaper4Barriers.Curve.prod_X_eq_monomial_colWordDeg :
∀ {R : Type u_1} [inst : CommSemiring R] {n : ℕ} (r : Fin n → Fin n),
  ∏ c, MvPolynomial.X (r c, c) = (MvPolynomial.monomial (PermPaper4Barriers.Curve.colWordDeg r)) 1
```

[`PermPaper4Barriers.Curve.permPoly_coeff_colWordDeg`](PermPaper4Barriers/CurveCore.lean#L321)

```lean
PermPaper4Barriers.Curve.permPoly_coeff_colWordDeg :
∀ {R : Type u_1} [inst : CommSemiring R] {n : ℕ} (r : Fin n → Fin n),
  (PermPaper4Barriers.Curve.permPoly R n).coeff (PermPaper4Barriers.Curve.colWordDeg r) =
    if Function.Bijective r then 1 else 0
```

[`PermPaper4Barriers.Curve.permPoly_coeff_of_not_colWord`](PermPaper4Barriers/CurveCore.lean#L360)

```lean
PermPaper4Barriers.Curve.permPoly_coeff_of_not_colWord :
∀ {R : Type u_1} [inst : CommSemiring R] {n : ℕ} (d : Fin n × Fin n →₀ ℕ),
  (∀ (r : Fin n → Fin n), d ≠ PermPaper4Barriers.Curve.colWordDeg r) →
    (PermPaper4Barriers.Curve.permPoly R n).coeff d = 0
```

[`PermPaper4Barriers.Curve.sum_curveAExp_univ`](PermPaper4Barriers/CurveCore.lean#L404)

```lean
PermPaper4Barriers.Curve.sum_curveAExp_univ :
∀ {n : ℕ}, 1 ≤ n → ∑ i, PermPaper4Barriers.Curve.curveAExp n i = PermPaper4Barriers.Curve.glynnG n - 1
```

[`PermPaper4Barriers.Curve.bijective_of_all_pos_rows_odd`](PermPaper4Barriers/CurveCore.lean#L442)

```lean
PermPaper4Barriers.Curve.bijective_of_all_pos_rows_odd :
∀ {n : ℕ} (r : Fin n → Fin n), (∀ (j : Fin (n - 1)), Odd {c | r c = ⟨↑j + 1, ⋯⟩}.card) → Function.Bijective r
```

[`PermPaper4Barriers.Curve.curveAParent_eq_sum`](PermPaper4Barriers/CurveCore.lean#L541)

```lean
PermPaper4Barriers.Curve.curveAParent_eq_sum :
∀ (K : Type u_1) [inst : Field K] (n : ℕ) (σ : Fin (n - 1) → Bool),
  PermPaper4Barriers.Curve.curveAParent K n σ =
    ∑ r,
      (MvPolynomial.monomial (PermPaper4Barriers.Curve.colWordDeg r))
        (∏ c,
          ↑(PermPaper4Barriers.Curve.curveASign σ (r c)) *
            Polynomial.X ^ PermPaper4Barriers.Curve.curveAExp n (r c))
```

[`PermPaper4Barriers.Curve.sum_curveAParity_mul_signs`](PermPaper4Barriers/CurveCore.lean#L555)

```lean
PermPaper4Barriers.Curve.sum_curveAParity_mul_signs :
∀ {n : ℕ},
  1 ≤ n →
    ∀ (r : Fin n → Fin n),
      ∑ σ, PermPaper4Barriers.Curve.curveAParity σ * ∏ c, PermPaper4Barriers.Curve.curveASign σ (r c) =
        if Function.Bijective r then ↑(PermPaper4Barriers.Curve.glynnG n) else 0
```

[`PermPaper4Barriers.Curve.curveA_weighted_sum_poly`](PermPaper4Barriers/CurveCore.lean#L670)

```lean
PermPaper4Barriers.Curve.curveA_weighted_sum_poly :
∀ (K : Type u_1) [inst : Field K] {n : ℕ},
  1 ≤ n →
    ∑ σ,
        MvPolynomial.C ↑(PermPaper4Barriers.Curve.curveAParity σ) *
          PermPaper4Barriers.Curve.curveAParent K n σ =
      MvPolynomial.C
          (↑(PermPaper4Barriers.Curve.glynnG n) * Polynomial.X ^ (PermPaper4Barriers.Curve.glynnG n - 1)) *
        PermPaper4Barriers.Curve.permPoly (Polynomial K) n
```

[`PermPaper4Barriers.Curve.curveA_generic_identity`](PermPaper4Barriers/CurveCore.lean#L745)

```lean
PermPaper4Barriers.Curve.curveA_generic_identity :
∀ (K : Type u_1) [inst : Field K] [CharZero K] {n : ℕ},
  2 ≤ n →
    ∑ σ,
        MvPolynomial.C (PermPaper4Barriers.Curve.curveAWeight K n σ) *
          (MvPolynomial.map (Algebra.algebraMap (Polynomial K) (RatFunc K)))
            (PermPaper4Barriers.Curve.curveAParent K n σ) =
      PermPaper4Barriers.Curve.permPoly (RatFunc K) n
```

[`PermPaper4Barriers.Curve.curveA_specializes_to_row0_prod`](PermPaper4Barriers/CurveCore.lean#L809)

```lean
PermPaper4Barriers.Curve.curveA_specializes_to_row0_prod :
∀ (K : Type u_1) [inst : Field K] {n : ℕ} (hn : 1 ≤ n) (σ : Fin (n - 1) → Bool),
  (PermPaper4Barriers.Curve.evalZeroPoly K n) (PermPaper4Barriers.Curve.curveAParent K n σ) =
    ∏ c, MvPolynomial.X (⟨0, hn⟩, c)
```

[`PermPaper4Barriers.Curve.curveA_pole_cleared_sum_vanishes`](PermPaper4Barriers/CurveCore.lean#L835)

```lean
PermPaper4Barriers.Curve.curveA_pole_cleared_sum_vanishes :
∀ (K : Type u_1) [inst : Field K] {n : ℕ},
  2 ≤ n →
    (PermPaper4Barriers.Curve.evalZeroPoly K n)
        (∑ σ,
          MvPolynomial.C ↑(PermPaper4Barriers.Curve.curveAParity σ) *
            PermPaper4Barriers.Curve.curveAParent K n σ) =
      0
```

[`PermPaper4Barriers.Curve.signMask_lt_glynnG`](PermPaper4Barriers/CurveCore.lean#L860)

```lean
PermPaper4Barriers.Curve.signMask_lt_glynnG :
∀ {n : ℕ} (σ : Fin (n - 1) → Bool), PermPaper4Barriers.Curve.signMask σ < PermPaper4Barriers.Curve.glynnG n
```

[`PermPaper4Barriers.Curve.signMask_injective`](PermPaper4Barriers/CurveCore.lean#L869)

```lean
PermPaper4Barriers.Curve.signMask_injective :
∀ {n : ℕ}, Function.Injective PermPaper4Barriers.Curve.signMask
```

[`PermPaper4Barriers.Curve.baseN_sum_lt_pow`](PermPaper4Barriers/CurveCore.lean#L886)

```lean
PermPaper4Barriers.Curve.baseN_sum_lt_pow :
∀ (n : ℕ) (f : ℕ → ℕ) (m : ℕ), (∀ k < m, f k < n) → ∑ k ∈ Finset.range m, f k * n ^ k < n ^ m
```

[`PermPaper4Barriers.Curve.baseNEncode_injective`](PermPaper4Barriers/CurveCore.lean#L897)

```lean
PermPaper4Barriers.Curve.baseNEncode_injective :
∀ {n : ℕ} (J : Finset (Fin n)), Function.Injective (PermPaper4Barriers.Curve.baseNEncode J)
```

[`PermPaper4Barriers.Curve.curveB_vandermonde_det_ne_zero`](PermPaper4Barriers/CurveCore.lean#L997)

```lean
PermPaper4Barriers.Curve.curveB_vandermonde_det_ne_zero :
∀ (K : Type u_1) [inst : Field K] [CharZero K] {n : ℕ} (J : Finset (Fin n))
  (words : Fin (PermPaper4Barriers.Curve.glynnG n) → ↥J → Fin n),
  Function.Injective words → (PermPaper4Barriers.Curve.curveBVandermondeMatrix K J words).det ≠ 0
```

[`PermPaper4Barriers.Curve.curveB_central_block_full_rank`](PermPaper4Barriers/CurveCore.lean#L1019)

```lean
PermPaper4Barriers.Curve.curveB_central_block_full_rank :
∀ (K : Type u_1) [inst : Field K] [CharZero K] {n : ℕ},
  4 ≤ n →
    ∀ (J : Finset (Fin n)),
      J.card = PermPaper4Barriers.Curve.halfR n ∨ J.card = PermPaper4Barriers.Curve.halfH n →
        ∃ words,
          Function.Injective words ∧ (PermPaper4Barriers.Curve.curveBVandermondeMatrix K J words).det ≠ 0
```

[`PermPaper4Barriers.Curve.curveBParent_sub_curveAParent_dvd`](PermPaper4Barriers/CurveCore.lean#L1054)

```lean
PermPaper4Barriers.Curve.curveBParent_sub_curveAParent_dvd :
∀ (K : Type u_1) [inst : Field K] (n : ℕ) (σ : Fin (n - 1) → Bool),
  ∃ R,
    PermPaper4Barriers.Curve.curveBParent K n σ - PermPaper4Barriers.Curve.curveAParent K n σ =
      MvPolynomial.C (Polynomial.X ^ PermPaper4Barriers.Curve.glynnG n) * R
```

[`PermPaper4Barriers.Curve.curveB_regular_limit_eq_perm`](PermPaper4Barriers/CurveCore.lean#L1093)

```lean
PermPaper4Barriers.Curve.curveB_regular_limit_eq_perm :
∀ (K : Type u_1) [inst : Field K] [CharZero K] {n : ℕ},
  2 ≤ n →
    ∃ Q_B,
      (MvPolynomial.map (Algebra.algebraMap (Polynomial K) (RatFunc K))) Q_B =
          ∑ σ,
            MvPolynomial.C (PermPaper4Barriers.Curve.curveAWeight K n σ) *
              (MvPolynomial.map (Algebra.algebraMap (Polynomial K) (RatFunc K)))
                (PermPaper4Barriers.Curve.curveBParent K n σ) ∧
        (PermPaper4Barriers.Curve.evalZeroPoly K n) Q_B = PermPaper4Barriers.Curve.permPoly K n
```

</details>

<details>
<summary>PermPaper4Barriers.CurveDerivative · 27 条源码定理 · 64 个内核声明</summary>

[`PermPaper4Barriers.CurveA.deriv_lin`](PermPaper4Barriers/CurveDerivative.lean#L23)

```lean
PermPaper4Barriers.CurveA.deriv_lin :
∀ {n : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i c d : Fin n),
  (MvPolynomial.pderiv (i, c)) (PermPaper4Barriers.CurveA.lin a d) =
    if c = d then MvPolynomial.C (a c i) else 0
```

[`PermPaper4Barriers.CurveA.deriv_prod`](PermPaper4Barriers/CurveDerivative.lean#L35)

```lean
PermPaper4Barriers.CurveA.deriv_prod :
∀ {n : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i c : Fin n) (J : Finset (Fin n)),
  (MvPolynomial.pderiv (i, c)) (∏ d ∈ J, PermPaper4Barriers.CurveA.lin a d) =
    if c ∈ J then MvPolynomial.C (a c i) * ∏ d ∈ J.erase c, PermPaper4Barriers.CurveA.lin a d else 0
```

[`PermPaper4Barriers.CurveA.partials_subproduct`](PermPaper4Barriers/CurveDerivative.lean#L50)

```lean
PermPaper4Barriers.CurveA.partials_subproduct :
∀ {n : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (xs : List (PermPaper4Barriers.Smith.Cell n)),
  PermPaper4Barriers.Smith.partials (∏ d, PermPaper4Barriers.CurveA.lin a d) xs = 0 ∨
    ∃ J r,
      J.card + xs.length = n ∧
        PermPaper4Barriers.Smith.partials (∏ d, PermPaper4Barriers.CurveA.lin a d) xs =
          r • ∏ d ∈ J, PermPaper4Barriers.CurveA.lin a d
```

[`PermPaper4Barriers.CurveA.subproduct_partial`](PermPaper4Barriers/CurveDerivative.lean#L70)

```lean
PermPaper4Barriers.CurveA.subproduct_partial :
∀ {n : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i : Fin n),
  (∀ (c : Fin n), a c i ≠ 0) →
    ∀ (m : ℕ) (J : Finset (Fin n)),
      J.card + m = n →
        ∃ xs r,
          xs.length = m ∧
            r ≠ 0 ∧
              PermPaper4Barriers.Smith.partials (∏ d, PermPaper4Barriers.CurveA.lin a d) xs =
                r • ∏ d ∈ J, PermPaper4Barriers.CurveA.lin a d
```

[`PermPaper4Barriers.CurveA.derivatives_prod`](PermPaper4Barriers/CurveDerivative.lean#L86)

```lean
PermPaper4Barriers.CurveA.derivatives_prod :
∀ {n j : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i : Fin n),
  (∀ (c : Fin n), a c i ≠ 0) →
    j ≤ n →
      PermPaper4Barriers.CurveA.derivatives j (∏ d, PermPaper4Barriers.CurveA.lin a d) =
        Submodule.span F (Set.range fun J => ∏ c ∈ ↑J, PermPaper4Barriers.CurveA.lin a c)
```

[`PermPaper4Barriers.CurveA.generic_lin`](PermPaper4Barriers/CurveDerivative.lean#L111)

```lean
PermPaper4Barriers.CurveA.generic_lin :
∀ {n : ℕ} (K : Type) [inst : Field K] (s : PermPaper4Barriers.Curve.Signs n) (c : Fin n),
  PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveASlot K n s c) =
    PermPaper4Barriers.CurveA.lin (PermPaper4Barriers.CurveA.entry K s) c
```

[`PermPaper4Barriers.CurveA.entry_first`](PermPaper4Barriers/CurveDerivative.lean#L115)

```lean
PermPaper4Barriers.CurveA.entry_first :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 1 ≤ n) (s : PermPaper4Barriers.Curve.Signs n) (c : Fin n),
  PermPaper4Barriers.CurveA.entry K s c ⟨0, hn⟩ = 1
```

[`PermPaper4Barriers.CurveA.deriv_eq`](PermPaper4Barriers/CurveDerivative.lean#L118)

```lean
PermPaper4Barriers.CurveA.deriv_eq :
∀ {n j : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    j ≤ n →
      ∀ (s : PermPaper4Barriers.Curve.Signs n),
        PermPaper4Barriers.CurveA.derivatives j
            (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s)) =
          Submodule.span (RatFunc K)
            (Set.range fun J =>
              PermPaper4Barriers.Curve.generic (∏ c ∈ ↑J, PermPaper4Barriers.Curve.curveASlot K n s c))
```

[`PermPaper4Barriers.CurveA.batch_eq`](PermPaper4Barriers/CurveDerivative.lean#L130)

```lean
PermPaper4Barriers.CurveA.batch_eq :
∀ {n j : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    j ≤ n →
      ∀ (S : Finset (PermPaper4Barriers.Curve.Signs n)),
        ⨆ s ∈ S,
            PermPaper4Barriers.CurveA.derivatives j
              (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s)) =
          PermPaper4Barriers.CurveA.space K j S
```

[`PermPaper4Barriers.CurveA.probe_lin`](PermPaper4Barriers/CurveDerivative.lean#L148)

```lean
PermPaper4Barriers.CurveA.probe_lin :
∀ {n : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i : Fin n) (J : Finset (Fin n)) (c : Fin n),
  (MvPolynomial.eval (PermPaper4Barriers.CurveA.probe F i J)) (PermPaper4Barriers.CurveA.lin a c) =
    if c ∈ J then a c i else 0
```

[`PermPaper4Barriers.CurveA.probe_subproduct`](PermPaper4Barriers/CurveDerivative.lean#L157)

```lean
PermPaper4Barriers.CurveA.probe_subproduct :
∀ {n j : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i : Fin n)
  (J T : PermPaper4Barriers.Curve.Columns n j),
  (MvPolynomial.eval (PermPaper4Barriers.CurveA.probe F i ↑J)) (∏ c ∈ ↑T, PermPaper4Barriers.CurveA.lin a c) =
    if T = J then ∏ c ∈ ↑J, a c i else 0
```

[`PermPaper4Barriers.CurveA.independent_subproducts`](PermPaper4Barriers/CurveDerivative.lean#L171)

```lean
PermPaper4Barriers.CurveA.independent_subproducts :
∀ {n : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i : Fin n),
  (∀ (c : Fin n), a c i ≠ 0) →
    ∀ (j : ℕ), LinearIndependent F fun T => ∏ c ∈ ↑T, PermPaper4Barriers.CurveA.lin a c
```

[`PermPaper4Barriers.CurveA.independent_slots`](PermPaper4Barriers/CurveDerivative.lean#L185)

```lean
PermPaper4Barriers.CurveA.independent_slots :
∀ {n : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i : Fin n),
  (∀ (c : Fin n), a c i ≠ 0) → LinearIndependent F (PermPaper4Barriers.CurveA.lin a)
```

[`PermPaper4Barriers.CurveA.derivative_rank`](PermPaper4Barriers/CurveDerivative.lean#L198)

```lean
PermPaper4Barriers.CurveA.derivative_rank :
∀ {n j : ℕ} {F : Type} [inst : Field F] (a : Fin n → Fin n → F) (i : Fin n),
  (∀ (c : Fin n), a c i ≠ 0) →
    j ≤ n →
      Module.finrank F ↥(PermPaper4Barriers.CurveA.derivatives j (∏ c, PermPaper4Barriers.CurveA.lin a c)) =
        n.choose j
```

[`PermPaper4Barriers.CurveA.generic_independent`](PermPaper4Barriers/CurveDerivative.lean#L204)

```lean
PermPaper4Barriers.CurveA.generic_independent :
∀ {n : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    ∀ (s : PermPaper4Barriers.Curve.Signs n),
      LinearIndependent (RatFunc K) fun c =>
        PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveASlot K n s c)
```

[`PermPaper4Barriers.CurveA.generic_dim`](PermPaper4Barriers/CurveDerivative.lean#L209)

```lean
PermPaper4Barriers.CurveA.generic_dim :
∀ {n j : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    j ≤ n →
      ∀ (s : PermPaper4Barriers.Curve.Signs n),
        Module.finrank (RatFunc K)
            ↥(PermPaper4Barriers.CurveA.derivatives j
                (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s))) =
          n.choose j
```

[`PermPaper4Barriers.CurveA.collision_dim`](PermPaper4Barriers/CurveDerivative.lean#L220)

```lean
PermPaper4Barriers.CurveA.collision_dim :
∀ {n j : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    j ≤ n →
      Module.finrank K
          ↥(⨆ s,
              PermPaper4Barriers.CurveA.derivatives j
                ((PermPaper4Barriers.Curve.evalZeroPoly K n) (PermPaper4Barriers.Curve.curveAParent K n s))) =
        n.choose j
```

[`PermPaper4Barriers.CurveA.curveA_dimensions`](PermPaper4Barriers/CurveDerivative.lean#L240)

```lean
PermPaper4Barriers.CurveA.curveA_dimensions :
∀ {n : ℕ} (K : Type) [inst : Field K],
  3 ≤ n →
    ∀ (s : PermPaper4Barriers.Curve.Signs n),
      (LinearIndependent (RatFunc K) fun c =>
          PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveASlot K n s c)) ∧
        Module.finrank (RatFunc K)
              ↥(PermPaper4Barriers.CurveA.derivatives 2
                  (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s))) =
            n.choose 2 ∧
          Module.finrank K
                ↥(⨆ u,
                    PermPaper4Barriers.CurveA.derivatives 1
                      ((PermPaper4Barriers.Curve.evalZeroPoly K n)
                        (PermPaper4Barriers.Curve.curveAParent K n u))) =
              n ∧
            n < n ^ 2
```

[`PermPaper4Barriers.CurveA.deriv_eq_B`](PermPaper4Barriers/CurveDerivative.lean#L254)

```lean
PermPaper4Barriers.CurveA.deriv_eq_B :
∀ {n j : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    j ≤ n →
      ∀ (a : PermPaper4Barriers.Curve.Masks n),
        PermPaper4Barriers.CurveA.derivatives j
            (PermPaper4Barriers.Curve.generic
              (PermPaper4Barriers.Curve.curveBParent K n ((PermPaper4Barriers.Curve.masks n).symm a))) =
          PermPaper4Barriers.Curve.parentSpace K a j
```

[`PermPaper4Barriers.CurveA.batch_eq_B`](PermPaper4Barriers/CurveDerivative.lean#L261)

```lean
PermPaper4Barriers.CurveA.batch_eq_B :
∀ {n j : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    j ≤ n →
      ⨆ a,
          PermPaper4Barriers.CurveA.derivatives j
            (PermPaper4Barriers.Curve.generic
              (PermPaper4Barriers.Curve.curveBParent K n ((PermPaper4Barriers.Curve.masks n).symm a))) =
        PermPaper4Barriers.Curve.layer K n j
```

[`PermPaper4Barriers.CurveA.saturated_derivatives_B`](PermPaper4Barriers/CurveDerivative.lean#L274)

```lean
PermPaper4Barriers.CurveA.saturated_derivatives_B :
∀ {n j : ℕ} (K : Type) [inst : Field K] [CharZero K],
  4 ≤ n →
    j = PermPaper4Barriers.Curve.halfR n ∨ j = PermPaper4Barriers.Curve.halfH n →
      Module.finrank K
          ↥(PermPaper4Barriers.Curve.special
              (⨆ a,
                PermPaper4Barriers.CurveA.derivatives j
                  (PermPaper4Barriers.Curve.generic
                    (PermPaper4Barriers.Curve.curveBParent K n
                      ((PermPaper4Barriers.Curve.masks n).symm a))))) =
        PermPaper4Barriers.Curve.glynnG n * PermPaper4Barriers.Curve.centralD n
```

[`PermPaper4Barriers.CurveA.physical_defect_B`](PermPaper4Barriers/CurveDerivative.lean#L286)

```lean
PermPaper4Barriers.CurveA.physical_defect_B :
∀ {n : ℕ} (K : Type) [inst : Field K] [CharZero K],
  4 ≤ n →
    PermPaper4Barriers.CurveA.physicalDefectB K n = PermPaper4Barriers.Curve.centralFlatSlack n ∧
      PermPaper4Barriers.CurveA.physicalDefectB K n < 0
```

[`PermPaper4Barriers.CurveA.laurent_slot`](PermPaper4Barriers/CurveDerivative.lean#L313)

```lean
PermPaper4Barriers.CurveA.laurent_slot :
∀ {n : ℕ} (K : Type) [inst : Field K] (s : PermPaper4Barriers.Curve.Signs n) (c : Fin n),
  PermPaper4Barriers.CurveA.laurent K
      (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveASlot K n s c)) =
    PermPaper4Barriers.CurveA.lin
      (fun c i =>
        (Algebra.algebraMap (RatFunc K) (LaurentSeries K)) (PermPaper4Barriers.CurveA.entry K s c i))
      c
```

[`PermPaper4Barriers.CurveA.laurent_identity`](PermPaper4Barriers/CurveDerivative.lean#L319)

```lean
PermPaper4Barriers.CurveA.laurent_identity :
∀ {n : ℕ} (K : Type) [inst : Field K] [CharZero K],
  2 ≤ n →
    ∑ s,
        MvPolynomial.C
            ((Algebra.algebraMap (RatFunc K) (LaurentSeries K))
              (PermPaper4Barriers.Curve.curveAWeight K n s)) *
          PermPaper4Barriers.CurveA.laurent K
            (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s)) =
      PermPaper4Barriers.Curve.permPoly (LaurentSeries K) n
```

[`PermPaper4Barriers.CurveA.laurent_dimensions`](PermPaper4Barriers/CurveDerivative.lean#L328)

```lean
PermPaper4Barriers.CurveA.laurent_dimensions :
∀ {n j : ℕ} (K : Type) [inst : Field K],
  1 ≤ n →
    j ≤ n →
      ∀ (s : PermPaper4Barriers.Curve.Signs n),
        (LinearIndependent (LaurentSeries K) fun c =>
            PermPaper4Barriers.CurveA.laurent K
              (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveASlot K n s c))) ∧
          Module.finrank (LaurentSeries K)
              ↥(PermPaper4Barriers.CurveA.derivatives j
                  (PermPaper4Barriers.CurveA.laurent K
                    (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s)))) =
            n.choose j
```

[`PermPaper4Barriers.CurveA.curveA_collision`](PermPaper4Barriers/CurveDerivative.lean#L344)

```lean
PermPaper4Barriers.CurveA.curveA_collision :
∀ {n : ℕ} (K : Type) [inst : Field K] [CharZero K] (hn : 3 ≤ n),
  ∑ s,
        MvPolynomial.C
            ((Algebra.algebraMap (RatFunc K) (LaurentSeries K))
              (PermPaper4Barriers.Curve.curveAWeight K n s)) *
          PermPaper4Barriers.CurveA.laurent K
            (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s)) =
      PermPaper4Barriers.Curve.permPoly (LaurentSeries K) n ∧
    (∀ (s : PermPaper4Barriers.Curve.Signs n),
        (LinearIndependent (LaurentSeries K) fun c =>
            PermPaper4Barriers.CurveA.laurent K
              (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveASlot K n s c))) ∧
          Module.finrank (LaurentSeries K)
                ↥(PermPaper4Barriers.CurveA.derivatives 2
                    (PermPaper4Barriers.CurveA.laurent K
                      (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.Curve.curveAParent K n s)))) =
              n.choose 2 ∧
            (PermPaper4Barriers.Curve.evalZeroPoly K n) (PermPaper4Barriers.Curve.curveAParent K n s) =
              ∏ c, MvPolynomial.X (⟨0, ⋯⟩, c)) ∧
      Module.finrank K
            ↥(⨆ s,
                PermPaper4Barriers.CurveA.derivatives 1
                  ((PermPaper4Barriers.Curve.evalZeroPoly K n)
                    (PermPaper4Barriers.Curve.curveAParent K n s))) =
          n ∧
        n < n ^ 2
```

[`PermPaper4Barriers.CurveA.derivatives_in_coordinates`](PermPaper4Barriers/CurveDerivative.lean#L371)

```lean
PermPaper4Barriers.CurveA.derivatives_in_coordinates :
∀ {n : ℕ} {F : Type} [inst : Field F] (j : ℕ) (p : MvPolynomial (PermPaper4Barriers.Smith.Cell n) F),
  Submodule.map (PermPaper4Barriers.CurveA.readLayer F n j) (PermPaper4Barriers.CurveA.derivatives j p) =
    PermPaper4Barriers.Smith.derivativeSpace j p
```

</details>

<details>
<summary>PermPaper4Barriers.CurveJets · 8 条源码定理 · 41 个内核声明</summary>

[`PermPaper4Barriers.CurveA.diagonal`](PermPaper4Barriers/CurveJets.lean#L37)

```lean
PermPaper4Barriers.CurveA.diagonal :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (J : PermPaper4Barriers.Curve.Columns n 3) (r s : Fin 4),
  (MvPolynomial.eval (PermPaper4Barriers.CurveA.jetProbe K hn J r)) (PermPaper4Barriers.CurveA.jet K hn J s) =
    if r = s then 1 else 0
```

[`PermPaper4Barriers.CurveA.off`](PermPaper4Barriers/CurveJets.lean#L43)

```lean
PermPaper4Barriers.CurveA.off :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (i j k : Fin n)
  (J T : PermPaper4Barriers.Curve.Columns n 3),
  T ≠ J →
    ∀ (s : Fin 4),
      (MvPolynomial.eval
            (PermPaper4Barriers.CurveA.detector K i j k (PermPaper4Barriers.CurveA.pick J).a
              (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c))
          (PermPaper4Barriers.CurveA.jet K hn T s) =
        0
```

[`PermPaper4Barriers.CurveA.last_zero`](PermPaper4Barriers/CurveJets.lean#L57)

```lean
PermPaper4Barriers.CurveA.last_zero :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (J T : PermPaper4Barriers.Curve.Columns n 3) (r : Fin 4),
  (MvPolynomial.eval (PermPaper4Barriers.CurveA.lastProbe K hn J)) (PermPaper4Barriers.CurveA.jet K hn T r) =
    0
```

[`PermPaper4Barriers.CurveA.last_one`](PermPaper4Barriers/CurveJets.lean#L65)

```lean
PermPaper4Barriers.CurveA.last_one :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (J : PermPaper4Barriers.Curve.Columns n 3),
  (MvPolynomial.eval (PermPaper4Barriers.CurveA.lastProbe K hn J))
      (PermPaper4Barriers.CurveA.third K hn (PermPaper4Barriers.CurveA.pick J).a
        (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c) =
    1
```

[`PermPaper4Barriers.CurveA.independent_jets`](PermPaper4Barriers/CurveJets.lean#L70)

```lean
PermPaper4Barriers.CurveA.independent_jets :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n),
  LinearIndependent K fun p => PermPaper4Barriers.CurveA.jet K hn p.1 p.2
```

[`PermPaper4Barriers.CurveA.triple_in`](PermPaper4Barriers/CurveJets.lean#L94)

```lean
PermPaper4Barriers.CurveA.triple_in :
∀ {n : ℕ} (K : Type) [inst : Field K] (J : PermPaper4Barriers.Curve.Columns n 3) {m : ℕ}
  {S : Finset (PermPaper4Barriers.Curve.Signs n)},
  PermPaper4Barriers.CurveA.mask n m ∈ S →
    PermPaper4Barriers.Curve.generic
        (PermPaper4Barriers.CurveA.triple K (PermPaper4Barriers.CurveA.pick J).a
          (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c m) ∈
      PermPaper4Barriers.CurveA.space K 3 S
```

[`PermPaper4Barriers.CurveA.members`](PermPaper4Barriers/CurveJets.lean#L101)

```lean
PermPaper4Barriers.CurveA.members :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) [CharZero K] (J : PermPaper4Barriers.Curve.Columns n 3)
  {S : Finset (PermPaper4Barriers.Curve.Signs n)},
  PermPaper4Barriers.CurveA.small n ⊆ S →
    PermPaper4Barriers.CurveA.base K hn (PermPaper4Barriers.CurveA.pick J).a
          (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c ∈
        PermPaper4Barriers.CurveA.limit K 3 S ∧
      PermPaper4Barriers.CurveA.first K hn (PermPaper4Barriers.CurveA.pick J).a
            (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c ∈
          PermPaper4Barriers.CurveA.limit K 3 S ∧
        PermPaper4Barriers.CurveA.second K hn (PermPaper4Barriers.CurveA.pick J).a
              (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c ∈
            PermPaper4Barriers.CurveA.limit K 3 S ∧
          (PermPaper4Barriers.CurveA.mask n 3 ∈ S ∨ PermPaper4Barriers.CurveA.mask n 7 ∈ S →
              PermPaper4Barriers.CurveA.mixed K hn (PermPaper4Barriers.CurveA.pick J).a
                  (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c ∈
                PermPaper4Barriers.CurveA.limit K 3 S) ∧
            (PermPaper4Barriers.CurveA.mask n 3 ∈ S →
              PermPaper4Barriers.CurveA.mask n 7 ∈ S →
                PermPaper4Barriers.CurveA.third K hn (PermPaper4Barriers.CurveA.pick J).a
                    (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c ∈
                  PermPaper4Barriers.CurveA.limit K 3 S)
```

[`PermPaper4Barriers.CurveA.four_span`](PermPaper4Barriers/CurveJets.lean#L114)

```lean
PermPaper4Barriers.CurveA.four_span :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) [CharZero K] {m : ℕ},
  m = 3 ∨ m = 7 →
    PermPaper4Barriers.CurveA.limit K 3 (PermPaper4Barriers.CurveA.mid n m) =
      Submodule.span K (Set.range fun p => PermPaper4Barriers.CurveA.jet K hn p.1 p.2)
```

</details>

<details>
<summary>PermPaper4Barriers.CurveLift · 14 条源码定理 · 57 个内核声明</summary>

[`PermPaper4Barriers.CurveA.L_zero`](PermPaper4Barriers/CurveLift.lean#L51)

```lean
PermPaper4Barriers.CurveA.L_zero :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (m : ℕ) (c : Fin n),
  PermPaper4Barriers.Curve.residue (PermPaper4Barriers.CurveA.L K m c) = MvPolynomial.X (⟨0, ⋯⟩, c)
```

[`PermPaper4Barriers.CurveA.sign_step`](PermPaper4Barriers/CurveLift.lean#L71)

```lean
PermPaper4Barriers.CurveA.sign_step :
∀ {n u v : ℕ} {d : Fin n},
  PermPaper4Barriers.CurveA.step u v d →
    ∀ (i : Fin n),
      PermPaper4Barriers.Curve.curveASign (PermPaper4Barriers.CurveA.mask n v) i -
          PermPaper4Barriers.Curve.curveASign (PermPaper4Barriers.CurveA.mask n u) i =
        if i = d then -2 else 0
```

[`PermPaper4Barriers.CurveA.L_step`](PermPaper4Barriers/CurveLift.lean#L90)

```lean
PermPaper4Barriers.CurveA.L_step :
∀ {n : ℕ} (K : Type) [inst : Field K] {u v : ℕ} {d : Fin n},
  PermPaper4Barriers.CurveA.step u v d →
    ∀ (c : Fin n),
      PermPaper4Barriers.CurveA.L K v c - PermPaper4Barriers.CurveA.L K u c =
        MvPolynomial.C (PermPaper4Barriers.CurveA.scale K (PermPaper4Barriers.Curve.curveAExp n d)) *
          MvPolynomial.X (d, c)
```

[`PermPaper4Barriers.CurveA.difference`](PermPaper4Barriers/CurveLift.lean#L108)

```lean
PermPaper4Barriers.CurveA.difference :
∀ {n : ℕ} (K : Type) [inst : Field K] {d : Fin n} {u v : ℕ},
  PermPaper4Barriers.CurveA.step u v d →
    ∀ (a b c : Fin n),
      PermPaper4Barriers.CurveA.triple K a b c v - PermPaper4Barriers.CurveA.triple K a b c u =
        PermPaper4Barriers.CurveA.scale K (PermPaper4Barriers.Curve.curveAExp n d) •
          PermPaper4Barriers.CurveA.Q K a b c d u v
```

[`PermPaper4Barriers.CurveA.Q_zero`](PermPaper4Barriers/CurveLift.lean#L117)

```lean
PermPaper4Barriers.CurveA.Q_zero :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (a b c d : Fin n) (u v : ℕ),
  PermPaper4Barriers.Curve.residue (PermPaper4Barriers.CurveA.Q K a b c d u v) =
    PermPaper4Barriers.CurveA.singleRow K hn d a b c
```

[`PermPaper4Barriers.CurveA.R_zero`](PermPaper4Barriers/CurveLift.lean#L134)

```lean
PermPaper4Barriers.CurveA.R_zero :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (a b c : Fin n),
  PermPaper4Barriers.Curve.residue (PermPaper4Barriers.CurveA.R K hn a b c) =
    PermPaper4Barriers.CurveA.mixed K hn a b c
```

[`PermPaper4Barriers.CurveA.Q_difference`](PermPaper4Barriers/CurveLift.lean#L140)

```lean
PermPaper4Barriers.CurveA.Q_difference :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (a b c : Fin n),
  PermPaper4Barriers.CurveA.Q K a b c ⟨1, ⋯⟩ 2 3 - PermPaper4Barriers.CurveA.Q K a b c ⟨1, ⋯⟩ 0 1 =
    PermPaper4Barriers.CurveA.scale K 2 • PermPaper4Barriers.CurveA.R K hn a b c
```

[`PermPaper4Barriers.CurveA.mix_difference`](PermPaper4Barriers/CurveLift.lean#L156)

```lean
PermPaper4Barriers.CurveA.mix_difference :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (a b c : Fin n),
  PermPaper4Barriers.CurveA.triple K a b c 3 - PermPaper4Barriers.CurveA.triple K a b c 2 -
      (PermPaper4Barriers.CurveA.triple K a b c 1 - PermPaper4Barriers.CurveA.triple K a b c 0) =
    (PermPaper4Barriers.CurveA.scale K 1 * PermPaper4Barriers.CurveA.scale K 2) •
      PermPaper4Barriers.CurveA.R K hn a b c
```

[`PermPaper4Barriers.CurveA.mix_difference7`](PermPaper4Barriers/CurveLift.lean#L170)

```lean
PermPaper4Barriers.CurveA.mix_difference7 :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (a b c : Fin n),
  2 •
      (PermPaper4Barriers.CurveA.triple K a b c 7 - PermPaper4Barriers.CurveA.triple K a b c 2 -
        (PermPaper4Barriers.CurveA.triple K a b c 1 - PermPaper4Barriers.CurveA.triple K a b c 0)) =
    (PermPaper4Barriers.CurveA.scale K 1 * PermPaper4Barriers.CurveA.scale K 2) •
      PermPaper4Barriers.CurveA.R7 K hn a b c
```

[`PermPaper4Barriers.CurveA.R7_zero`](PermPaper4Barriers/CurveLift.lean#L187)

```lean
PermPaper4Barriers.CurveA.R7_zero :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (a b c : Fin n),
  PermPaper4Barriers.Curve.residue (PermPaper4Barriers.CurveA.R7 K hn a b c) =
    2 • PermPaper4Barriers.CurveA.mixed K hn a b c
```

[`PermPaper4Barriers.CurveA.scale_ne`](PermPaper4Barriers/CurveLift.lean#L195)

```lean
PermPaper4Barriers.CurveA.scale_ne :
∀ (K : Type) [inst : Field K] [CharZero K] (d : ℕ), PermPaper4Barriers.CurveA.scale K d ≠ 0
```

[`PermPaper4Barriers.CurveA.lift_scaled`](PermPaper4Barriers/CurveLift.lean#L202)

```lean
PermPaper4Barriers.CurveA.lift_scaled :
∀ {n : ℕ} {K : Type} [inst : Field K] (S : Submodule (RatFunc K) (MvPolynomial (Fin n × Fin n) (RatFunc K)))
  (p : PermPaper4Barriers.CurveA.Poly K n) {s : Polynomial K},
  s ≠ 0 →
    PermPaper4Barriers.Curve.generic (s • p) ∈ S →
      PermPaper4Barriers.Curve.residue p ∈ PermPaper4Barriers.Curve.special S
```

[`PermPaper4Barriers.CurveA.lift_step`](PermPaper4Barriers/CurveLift.lean#L210)

```lean
PermPaper4Barriers.CurveA.lift_step :
∀ {n : ℕ} {K : Type} [inst : Field K] [CharZero K]
  (S : Submodule (RatFunc K) (MvPolynomial (Fin n × Fin n) (RatFunc K))) (hn : 4 ≤ n) (a b c d : Fin n)
  {u v : ℕ},
  PermPaper4Barriers.CurveA.step u v d →
    PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c u) ∈ S →
      PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c v) ∈ S →
        PermPaper4Barriers.CurveA.singleRow K hn d a b c ∈ PermPaper4Barriers.Curve.special S
```

[`PermPaper4Barriers.CurveA.lifts`](PermPaper4Barriers/CurveLift.lean#L218)

```lean
PermPaper4Barriers.CurveA.lifts :
∀ {n : ℕ} (K : Type) [inst : Field K] [CharZero K] (hn : 4 ≤ n) (a b c : Fin n)
  (S : Submodule (RatFunc K) (MvPolynomial (Fin n × Fin n) (RatFunc K))),
  PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c 0) ∈ S →
    PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c 1) ∈ S →
      PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c 2) ∈ S →
        PermPaper4Barriers.CurveA.base K hn a b c ∈ PermPaper4Barriers.Curve.special S ∧
          PermPaper4Barriers.CurveA.first K hn a b c ∈ PermPaper4Barriers.Curve.special S ∧
            PermPaper4Barriers.CurveA.second K hn a b c ∈ PermPaper4Barriers.Curve.special S ∧
              (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c 3) ∈ S ∨
                    PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c 7) ∈ S →
                  PermPaper4Barriers.CurveA.mixed K hn a b c ∈ PermPaper4Barriers.Curve.special S) ∧
                (PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c 3) ∈ S →
                  PermPaper4Barriers.Curve.generic (PermPaper4Barriers.CurveA.triple K a b c 7) ∈ S →
                    PermPaper4Barriers.CurveA.third K hn a b c ∈ PermPaper4Barriers.Curve.special S)
```

</details>

<details>
<summary>PermPaper4Barriers.CurveMinor · 11 条源码定理 · 33 个内核声明</summary>

[`PermPaper4Barriers.CurveA.extend`](PermPaper4Barriers/CurveMinor.lean#L36)

```lean
PermPaper4Barriers.CurveA.extend :
∀ {n : ℕ} (r t : Fin 3 ↪ Fin n) (σ : Equiv.Perm (Fin 3)),
  ∃ p,
    (∀ (i : Fin 3), p (r i) = t (σ i)) ∧
      PermPaper4Barriers.Smith.word (↑(PermPaper4Barriers.CurveA.rowSet r)) p =
          PermPaper4Barriers.CurveA.exponent r t σ ∧
        Finset.map (Equiv.toEmbedding p) ↑(PermPaper4Barriers.CurveA.rowSet r) =
          ↑(PermPaper4Barriers.CurveA.rowSet t)
```

[`PermPaper4Barriers.CurveA.exponent_injective`](PermPaper4Barriers/CurveMinor.lean#L51)

```lean
PermPaper4Barriers.CurveA.exponent_injective :
∀ {n : ℕ} (r t : Fin 3 ↪ Fin n), Function.Injective (PermPaper4Barriers.CurveA.exponent r t)
```

[`PermPaper4Barriers.CurveA.supports`](PermPaper4Barriers/CurveMinor.lean#L62)

```lean
PermPaper4Barriers.CurveA.supports :
∀ {n : ℕ} (r t : Fin 3 ↪ Fin n) (d : PermPaper4Barriers.Smith.Mono n 3),
  d ∈
      (PermPaper4Barriers.Smith.minors n 3).supp
        (PermPaper4Barriers.CurveA.rowSet r, PermPaper4Barriers.CurveA.rowSet t) ↔
    ∃ σ, PermPaper4Barriers.CurveA.exponent r t σ = ↑d
```

[`PermPaper4Barriers.CurveA.subperm_target`](PermPaper4Barriers/CurveMinor.lean#L87)

```lean
PermPaper4Barriers.CurveA.subperm_target :
∀ {n : ℕ} (K : Type) [inst : Field K] (r t : Fin 3 ↪ Fin n),
  PermPaper4Barriers.CurveA.subperm K r t ∈ PermPaper4Barriers.CurveA.target K n
```

[`PermPaper4Barriers.CurveA.perms`](PermPaper4Barriers/CurveMinor.lean#L119)

```lean
PermPaper4Barriers.CurveA.perms :
Finset.univ =
  {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1}
```

[`PermPaper4Barriers.CurveA.monomial_three`](PermPaper4Barriers/CurveMinor.lean#L128)

```lean
PermPaper4Barriers.CurveA.monomial_three :
∀ {n : ℕ} (K : Type) [inst : Field K] (r t : Fin 3 ↪ Fin n) (σ : Equiv.Perm (Fin 3)),
  (MvPolynomial.monomial (PermPaper4Barriers.CurveA.exponent r t σ)) 1 =
    MvPolynomial.X (r 0, t (σ 0)) * MvPolynomial.X (r 1, t (σ 1)) * MvPolynomial.X (r 2, t (σ 2))
```

[`PermPaper4Barriers.CurveA.cross_target`](PermPaper4Barriers/CurveMinor.lean#L138)

```lean
PermPaper4Barriers.CurveA.cross_target :
∀ {n : ℕ} (K : Type) [inst : Field K] {i j k a b c : Fin n},
  i ≠ j →
    i ≠ k →
      j ≠ k →
        a ≠ b →
          a ≠ c → b ≠ c → PermPaper4Barriers.CurveA.cross K i j k a b c ∈ PermPaper4Barriers.CurveA.target K n
```

[`PermPaper4Barriers.CurveA.support_matching`](PermPaper4Barriers/CurveMinor.lean#L146)

```lean
PermPaper4Barriers.CurveA.support_matching :
∀ {n : ℕ} (K : Type) [inst : Field K] {v : PermPaper4Barriers.Smith.Mono n 3 → K},
  v ∈ (PermPaper4Barriers.Smith.minors n 3).space K →
    ∀ (d : PermPaper4Barriers.Smith.Mono n 3), v d ≠ 0 → ∃ s p, PermPaper4Barriers.Smith.word (↑s) p = ↑d
```

[`PermPaper4Barriers.CurveA.two_row_vanish`](PermPaper4Barriers/CurveMinor.lean#L165)

```lean
PermPaper4Barriers.CurveA.two_row_vanish :
∀ {n : ℕ} (K : Type) [inst : Field K] {i j : Fin n},
  i ≠ j →
    ∀ (x : PermPaper4Barriers.Smith.Cell n → K),
      (∀ (r t : Fin n), r ≠ i → r ≠ j → x (r, t) = 0) →
        ∀ {f : PermPaper4Barriers.CurveA.Form n K},
          f ∈ PermPaper4Barriers.CurveA.target K n → (MvPolynomial.eval x) f = 0
```

[`PermPaper4Barriers.CurveA.target_vanish_embedding`](PermPaper4Barriers/CurveMinor.lean#L191)

```lean
PermPaper4Barriers.CurveA.target_vanish_embedding :
∀ {n : ℕ} (K : Type) [inst : Field K] {i j : Fin n},
  i ≠ j →
    ∀ (cols : Fin 3 ↪ Fin n) {f : PermPaper4Barriers.CurveA.Form n K},
      f ∈ PermPaper4Barriers.CurveA.target K n →
        (MvPolynomial.eval fun p => if p = (i, cols 0) ∨ p = (i, cols 1) ∨ p = (j, cols 2) then 1 else 0) f =
          0
```

[`PermPaper4Barriers.CurveA.target_vanish`](PermPaper4Barriers/CurveMinor.lean#L199)

```lean
PermPaper4Barriers.CurveA.target_vanish :
∀ {n : ℕ} (K : Type) [inst : Field K] {i j a b c : Fin n},
  i ≠ j →
    a ≠ b →
      a ≠ c →
        b ≠ c →
          ∀ {f : PermPaper4Barriers.CurveA.Form n K},
            f ∈ PermPaper4Barriers.CurveA.target K n →
              (MvPolynomial.eval fun p => if p = (i, a) ∨ p = (i, b) ∨ p = (j, c) then 1 else 0) f = 0
```

</details>

<details>
<summary>PermPaper4Barriers.CurveQuotient · 14 条源码定理 · 52 个内核声明</summary>

[`PermPaper4Barriers.CurveA.to_limit`](PermPaper4Barriers/CurveQuotient.lean#L24)

```lean
PermPaper4Barriers.CurveA.to_limit :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ (S : Finset (PermPaper4Barriers.Curve.Signs n)),
      PermPaper4Barriers.CurveA.flatBatch K S = PermPaper4Barriers.CurveA.limit K 3 S
```

[`PermPaper4Barriers.CurveA.finite_batch`](PermPaper4Barriers/CurveQuotient.lean#L28)

```lean
PermPaper4Barriers.CurveA.finite_batch :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ (S : Finset (PermPaper4Barriers.Curve.Signs n)),
      FiniteDimensional K ↥(PermPaper4Barriers.CurveA.flatBatch K S)
```

[`PermPaper4Barriers.CurveA.finite_image`](PermPaper4Barriers/CurveQuotient.lean#L33)

```lean
PermPaper4Barriers.CurveA.finite_image :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ (S : Finset (PermPaper4Barriers.Curve.Signs n)),
      FiniteDimensional K ↥(PermPaper4Barriers.CurveA.projected K S)
```

[`PermPaper4Barriers.CurveA.mixed_target`](PermPaper4Barriers/CurveQuotient.lean#L38)

```lean
PermPaper4Barriers.CurveA.mixed_target :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (J : PermPaper4Barriers.Curve.Columns n 3),
  PermPaper4Barriers.CurveA.mixed K hn (PermPaper4Barriers.CurveA.pick J).a
      (PermPaper4Barriers.CurveA.pick J).b (PermPaper4Barriers.CurveA.pick J).c ∈
    PermPaper4Barriers.CurveA.target K n
```

[`PermPaper4Barriers.CurveA.dual_pair`](PermPaper4Barriers/CurveQuotient.lean#L52)

```lean
PermPaper4Barriers.CurveA.dual_pair :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (J T : PermPaper4Barriers.Curve.Columns n 3) (r s : Fin 4),
  (MvPolynomial.eval (PermPaper4Barriers.CurveA.scan K hn J r)) (PermPaper4Barriers.CurveA.visible K hn T s) =
    if (J, r) = (T, s) then 1 else 0
```

[`PermPaper4Barriers.CurveA.scan_target`](PermPaper4Barriers/CurveQuotient.lean#L82)

```lean
PermPaper4Barriers.CurveA.scan_target :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n) (J : PermPaper4Barriers.Curve.Columns n 3) (r : Fin 4)
  {f : PermPaper4Barriers.CurveA.Form n K},
  f ∈ PermPaper4Barriers.CurveA.target K n →
    (MvPolynomial.eval (PermPaper4Barriers.CurveA.scan K hn J r)) f = 0
```

[`PermPaper4Barriers.CurveA.output_independent`](PermPaper4Barriers/CurveQuotient.lean#L94)

```lean
PermPaper4Barriers.CurveA.output_independent :
∀ {n : ℕ} (K : Type) [inst : Field K] (hn : 4 ≤ n),
  LinearIndependent K (PermPaper4Barriers.CurveA.output K hn)
```

[`PermPaper4Barriers.CurveA.quotient_formula`](PermPaper4Barriers/CurveQuotient.lean#L109)

```lean
PermPaper4Barriers.CurveA.quotient_formula :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ (S : Finset (PermPaper4Barriers.Curve.Signs n)),
      PermPaper4Barriers.CurveA.kflat K S +
          Module.finrank K ↥(PermPaper4Barriers.CurveA.flatBatch K S ⊓ PermPaper4Barriers.CurveA.target K n) =
        Module.finrank K ↥(PermPaper4Barriers.CurveA.flatBatch K S)
```

[`PermPaper4Barriers.CurveA.middle_eq`](PermPaper4Barriers/CurveQuotient.lean#L122)

```lean
PermPaper4Barriers.CurveA.middle_eq :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ [CharZero K] {m : ℕ},
      m = 3 ∨ m = 7 →
        PermPaper4Barriers.CurveA.projected K (PermPaper4Barriers.CurveA.mid n m) =
          PermPaper4Barriers.CurveA.projected K (PermPaper4Barriers.CurveA.small n)
```

[`PermPaper4Barriers.CurveA.small_rank`](PermPaper4Barriers/CurveQuotient.lean#L137)

```lean
PermPaper4Barriers.CurveA.small_rank :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ [CharZero K], PermPaper4Barriers.CurveA.kflat K (PermPaper4Barriers.CurveA.small n) = 3 * n.choose 3
```

[`PermPaper4Barriers.CurveA.full_lower`](PermPaper4Barriers/CurveQuotient.lean#L170)

```lean
PermPaper4Barriers.CurveA.full_lower :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ [CharZero K], 4 * n.choose 3 ≤ PermPaper4Barriers.CurveA.kflat K (PermPaper4Barriers.CurveA.full n)
```

[`PermPaper4Barriers.CurveA.full_rank`](PermPaper4Barriers/CurveQuotient.lean#L190)

```lean
PermPaper4Barriers.CurveA.full_rank :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ [CharZero K], PermPaper4Barriers.CurveA.kflat K (PermPaper4Barriers.CurveA.full n) = 4 * n.choose 3
```

[`PermPaper4Barriers.CurveA.marginal`](PermPaper4Barriers/CurveQuotient.lean#L224)

```lean
PermPaper4Barriers.CurveA.marginal :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ [CharZero K],
      PermPaper4Barriers.CurveA.kflat K
            (Insert.insert (PermPaper4Barriers.CurveA.mask n 7) (PermPaper4Barriers.CurveA.small n)) =
          PermPaper4Barriers.CurveA.kflat K (PermPaper4Barriers.CurveA.small n) ∧
        PermPaper4Barriers.CurveA.kflat K
            (Insert.insert (PermPaper4Barriers.CurveA.mask n 7) (PermPaper4Barriers.CurveA.mid n 3)) =
          PermPaper4Barriers.CurveA.kflat K (PermPaper4Barriers.CurveA.mid n 3) + n.choose 3
```

[`PermPaper4Barriers.CurveA.non_submodular`](PermPaper4Barriers/CurveQuotient.lean#L235)

```lean
PermPaper4Barriers.CurveA.non_submodular :
∀ {n : ℕ} (K : Type) [inst : Field K],
  4 ≤ n →
    ∀ [CharZero K],
      have S := PermPaper4Barriers.CurveA.mid n 3;
      have T := PermPaper4Barriers.CurveA.mid n 7;
      PermPaper4Barriers.CurveA.kflat K S + PermPaper4Barriers.CurveA.kflat K T <
        PermPaper4Barriers.CurveA.kflat K (S ∪ T) + PermPaper4Barriers.CurveA.kflat K (S ∩ T)
```

</details>
