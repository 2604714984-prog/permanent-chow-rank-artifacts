# Paper 6 · R107 核心分析与有理验证

已完成 Wave-1 Track C 的 Phase 1。整库 [构建](BUILD.txt) 和 [内核重放](REPLAY_AUDIT.txt) 均返回 0。268 条手写定理均可通过 [Lean 输出的完整签名](SIGNATURES.md) 查阅类型、量词、前提及源码位置。Paper 6 的 Theorem 1 和 Theorem 2 尚待 Phase 2 从原始分解推到最终数值界。

| 入口 | 实现模块数 | 具名定理 | 内核定理常量 | 重放声明 |
| --- | ---: | ---: | ---: | ---: |
| [MasterBudget](PermR107Core/MasterBudget.lean) | 10 | 81 | 301 | 366 |
| [SafeTruncation](PermR107Core/SafeTruncation.lean) | 13 | 94 | 182 | 248 |
| [SpectralShiftAndCoupling](PermR107Core/SpectralShiftAndCoupling.lean) | 1 | 53 | 159 | 179 |
| [RationalKernel](PermR107Core/RationalKernel.lean) | 5 | 40 | 110 | 133 |
| [总入口](PermR107Core.lean) | 1 | 0 | 0 | 0 |
| 合计 | 30 | 268 | 752 | 926 |

全部 31 个项目 Lean 文件包括 30 个库模块和单独的 [AxiomAudit.lean](PermR107Core/AxiomAudit.lean) 驱动。表按声明所属文件归类。752 个定理常量包含 Lean 生成的投影、定义展开、化简辅助证明等。926 个声明另含定义、结构和消去器等。预置依赖不计入项目统计。

## 验收办法

- 本机 Windows 原生 Lean 4.36.0，预置 mathlib v4.36.0。[lakefile.toml](lakefile.toml) 直接引用 `.lake/packages/mathlib`。[清单](lake-manifest.json) 将所有传递依赖也解析到预置本地目录。保留这些包及其已编译文件即可离线复现。
- 在本目录、工具链已加入 PATH 的静默 PowerShell 中执行下列命令。构建和重放应分别检查退出码。

```powershell
$env:OMP_NUM_THREADS = "1"
$env:LEAN_NUM_THREADS = "2"
lake build *> BUILD.txt
if ($LASTEXITCODE -ne 0) { throw "build failed" }
lake env lean PermR107Core/AxiomAudit.lean *> REPLAY_AUDIT.txt
if ($LASTEXITCODE -ne 0) { throw "replay failed" }
```

- 驱动以私有级别导入总入口，并与库目录下的源码清单对照。拒绝遗漏模块、重名声明、与依赖环境重叠的名称、额外公理以及不安全或非全定义的声明。用外部导入重建基底后执行 `base.toKernelEnv.replay todo`，再逐项查找重放结果并收集传递公理。白名单为 `propext`、`Classical.choice`、`Quot.sound`。驱动本身只执行检查，不引入数学声明。
- 日志最后一行为 `modules=30 replay=926 verified=926 kernel_theorems=752`。各模块声明数之和为 926，全部通过。源码禁用项扫描为零。定理签名来自导入最终库后的 `#check @全名`。签名索引和源码中的 268 条具名定理一一对应。

## 证明范围与接口

按 [论文源码](../../paper6_alln_towerfree_bounds/PAPER6_EXPLICIT_ALLN_CHOW_RANK.tex) 的公式标签定位，计算定义对照 [verify_r107_certificate.py](../../paper6_alln_towerfree_bounds/verify_r107_certificate.py)。

### §3 全表预算

- `Table.table_budget` 取任意有限维层上的联合子空间、顶次配对和联合乘子族作为输入。从拉回秩等于 $\binom nj^2$、联合乘积落入相应配对核、存在各父同时单射的乘子这三个上游事实出发，证明固定父序消元、理想包含、注入界和全表预算。`Table.topPair_rank` 在带标签槽集上证明非零权重的补集配对满秩。`master_weighted_budget` 给出特征零域的坐标接口。两种形式都保留同一套子空间。
- 奇阶各付费箭头在四臂合计出现两次。偶阶跨越中心的箭头只出现一次且价格为零。端点用实际限制秩扣除重复，分块分别取较小费用。槽乘积张成证明允许线性相关、重复或成比例的因子。
- `capacity_to_profile` 合并 (107-13) 的补次数变换、两个取整端点、有限拟阵秩下界、最小范数凸包点及逐段 (8E)。`defect_profile_marginal` 只需终点弦下界和终点单调界，对所有不超过 $f(n)$ 的自然数 $k$ 成立。`uniform_marginal_dichotomy` 给出均匀凸包点或非空整数秩违例见证。

### §5 截断与最优性

- 四阶参数采用 $\mathbb E X^4-v^2\le R$。有限谱和实对称或复 Hermitian 矩阵均有 (107-1)、(107-2) 的定理。商的比较直接利用 $4\sqrt{rs}\le4s<a$，包含坐标轴。多项式只需有限项、非负系数和每项的 $z_v$ 指数至少为 1。
- `Jacobi.proposition_four` 覆盖任意实数 Borel 概率律的可行区间、两类根的存在唯一性和所有分支。用 `IsGreatest` 表示可达的最大值。三原子支给出正交特征基和第一坐标谱权重，刚性双原子支证明几乎处处的支撑约束以及所有测试函数的积分唯一性。
- `paired_loewner` 与 `pairMatrix_posDef` 证明 $v'v'^T\preceq L$ 和正定性。`paired_test_charge` 使用同一测试的实 Hilbert–Schmidt 坐标、两项零迹及范数与联合迹上界。`charge_attained` 给出合并后单变量上界的取等点。上游箭头到该测试目标的估计仍须由 Phase 2 接入。

### §6 与附录 B

- (107-8) 直接取 Hermitian 矩阵的上下序界。(107-9) 使用 (107-7) 闭路恒等式、三阶迹公式和 $4b\ge\beta$。`shift_cfc` 允许任意矩阵共轭压缩。`remainder_trace_matrix` 用两个特征基的重叠权处理不交换情形。
- 证明 (K)、原阈值下的双均值扣减、移位阈值与 (M)。偏度 (skew1) 由谱界推出。(31-32a) 和 (G) 使用 `Shift.SymSquare` 或相应矩阵定理列出的对称平方条目、行和、总质量、投影约束。

### §7.2 与附录 C

- `root_lo` 与 `root_up` 使用 $10^{14}$ 网格上的有理数向下取整和自然数整数平方根。恰好落在网格上时上界不加一。`tangent_cert` 接受 $a,b,c$ 和候选被开方数，检查同一个分子的接触条件，输出分母上下界。三种脚本参数均可代入。有限段使用 (107-2) 及全商单调性时另需 $a\ge1/16$。`joint_cost_cert` 先向上舍入两项系数，后向下舍入最终分母里的根，涵盖总系数为零。
- C-01 三个方差 $1/1000,1/100,1/20$ 共用 $a=17/117$。每例都以整数网格见证严格有理夹逼。`anti_bug` 还给出满足矩约束的真实双原子分布，证明旧式严格低估且新式有效。
- 第一组 Jacobi 回归的最大值为 $6/625=0.0096$。第二组 $a=73/64,v=1,\kappa=1,R=21/16$ 的最优 $h_*=7/8,b=0$，最大值 $385/4096$。有理等式包含首一正交多项式基下的矩阵作用、节点、权重、前四阶矩与四次式。两个实数最大值另由命题 4 的一般证明得到。
- Rademacher 递推从最后一个独立公平符号的条件平均推导，含偶数步零点质量。归一化矩从 $n=1$ 起按奇偶闭式证明 $b_n\le2n,c_n\le8n^2,d_n\le48n^3$。

## Phase 2 交接

1. 从原域普通永久式分解构造联合像、逐层乘子、顶次配对拉回和实际分块投影。将已有公共二次式及 apolar 秩结果接入 `Table.table_budget`，保持父序和真实相继商。
2. 证明阈值图网络流与割容量界，从拟阵边际接到 Cauchy–Binet 同步平衡、极限和基域处理。
3. 完成 swap harmonics、星形压缩、闭路 (107-7)、联合迹及对称平方投影数据的构造。把箭头不等式、同一测试的坐标和格点参数接到 (32c)、(I)、(M)。
4. 将有理原语扩成完整证书验证，包括逐阶所有网格、参数分段、容量与端点检查、全表结算、无限尾段余项和最终常数。当前未在 Lean 中逐项执行完整 Python 证书，亦未宣告 Theorem 1 或 Theorem 2 完成。

## 逐条定理与公式对照

下列名称省略共同前缀 `PermR107Core.`。点击定理名可查看完整签名，再从该条标题跳转到源码。各节中的辅助定理按其服务的公式归组。

### 全表预算、分块与边际

**[BudgetArms](PermR107Core/BudgetArms.lean)** · 12 条

- §3 · 两臂与箭头的递推　[`arm_step`](SIGNATURES.md#t001)、[`tails_step`](SIGNATURES.md#t002)、[`arm_pair`](SIGNATURES.md#t003)、[`tails_pair`](SIGNATURES.md#t004)
- §3 · (masterA) 两种奇偶计数与望远镜求和　[`odd_arm_multiplicity`](SIGNATURES.md#t005)、[`even_arm_multiplicity`](SIGNATURES.md#t006)、[`arm_telescope`](SIGNATURES.md#t007)、[`arm_four_layers`](SIGNATURES.md#t008)
- §3 · (inj-pay) 与偶阶免费跨层箭头　[`layerSize_pos`](SIGNATURES.md#t009)、[`injection_ceiling`](SIGNATURES.md#t010)、[`free_straddling_arrow`](SIGNATURES.md#t011)
- 命题 1 · (masterA) 的维数形式　[`master_weighted_budget_dimensions`](SIGNATURES.md#t012)

**[BudgetPairing](PermR107Core/BudgetPairing.lean)** · 6 条

- 命题 1 · (endprice) 限制配对与余维损失　[`composition_rank_lower`](SIGNATURES.md#t013)、[`pairing_pullback_codimension`](SIGNATURES.md#t014)、[`endpoint_cost_minimal`](SIGNATURES.md#t015)、[`endprice`](SIGNATURES.md#t016)
- 命题 1 · (masterA) 端点直和秩与拉回　[`sumPairing_rank`](SIGNATURES.md#t017)、[`endpoint_from_pullback`](SIGNATURES.md#t018)

**[Table](PermR107Core/Table.lean)** · 16 条

- §3 · 固定父序下联合像的逐层消元　[`Table.inc_le_image`](SIGNATURES.md#t019)、[`Table.next_flag`](SIGNATURES.md#t020)、[`Table.rank_map_inj`](SIGNATURES.md#t021)、[`Table.rank_flag`](SIGNATURES.md#t022)、[`Table.telescope`](SIGNATURES.md#t023)、[`Table.eliminate`](SIGNATURES.md#t024)
- §3 · (idealinc)、(inj-pay) 乘子族与注入　[`Table.products_le`](SIGNATURES.md#t025)、[`Table.products_rank`](SIGNATURES.md#t026)
- 命题 1 · (endprice) 与配对核　[`Table.project_inj`](SIGNATURES.md#t027)、[`Table.actual_endpoint`](SIGNATURES.md#t028)、[`Table.actual_endprice`](SIGNATURES.md#t029)、[`Table.null_rank`](SIGNATURES.md#t030)
- 命题 1 · (masterA) 联合子空间形式　[`Table.table_budget`](SIGNATURES.md#t031)
- §3 · (coprod) 所用顶次配对的补集坐标及满秩性　[`Table.opposite_injective`](SIGNATURES.md#t032)、[`Table.layer_dim`](SIGNATURES.md#t033)、[`Table.topPair_rank`](SIGNATURES.md#t034)

**[BudgetBlocks](PermR107Core/BudgetBlocks.lean)** · 3 条

- 引理 2 · (107-12)、(107-13) 分块计数与自适应折扣　[`block_count`](SIGNATURES.md#t035)、[`projected_block_cap`](SIGNATURES.md#t036)、[`blockwise_lowrank_envelope`](SIGNATURES.md#t037)

**[BudgetProducts](PermR107Core/BudgetProducts.lean)** · 3 条

- 引理 2 · (107-13) 槽乘积在对称幂中的张成与投影秩　[`slot_product_mem_span`](SIGNATURES.md#t038)、[`slot_projection_rank`](SIGNATURES.md#t039)、[`slot_projection_rank_of_span`](SIGNATURES.md#t040)

**[BudgetPascal](PermR107Core/BudgetPascal.lean)** · 12 条

- 引理 3(a) · 初始次水平集与相邻 Pascal 平均　[`pascal_has_parent`](SIGNATURES.md#t041)、[`pascal_sublevel_interval`](SIGNATURES.md#t042)、[`rawCap_ratio`](SIGNATURES.md#t043)、[`initial_sublevel_interval`](SIGNATURES.md#t044)
- 引理 3(a) · (107-13) 的补次数与闭式卷积　[`cap_complement`](SIGNATURES.md#t045)、[`capRatio_init`](SIGNATURES.md#t046)、[`capRatio_mul`](SIGNATURES.md#t047)、[`capNumerator_pascal`](SIGNATURES.md#t048)、[`capRatio_pascal`](SIGNATURES.md#t049)
- 引理 3(a) · 两端认证与秩下界　[`capRatio_interval`](SIGNATURES.md#t050)、[`capRatio_mono_rank`](SIGNATURES.md#t051)、[`defect_rank_boundary`](SIGNATURES.md#t052)

**[BudgetGreedy](PermR107Core/BudgetGreedy.lean)** · 7 条

- 引理 3(b,c) · 拟阵贪心、凸包及最小范数变分　[`slotRank_of_basis`](SIGNATURES.md#t053)、[`indep_card_le_slotRank`](SIGNATURES.md#t054)、[`greedy_chain`](SIGNATURES.md#t055)、[`vertex_sum`](SIGNATURES.md#t056)、[`marginal_sum_rank`](SIGNATURES.md#t057)、[`marginal_min_exists`](SIGNATURES.md#t058)、[`marginal_variation`](SIGNATURES.md#t059)

**[BudgetSorted](PermR107Core/BudgetSorted.lean)** · 6 条

- 引理 3(b) · 严格前缀饱和与方差比较　[`initSlots_full`](SIGNATURES.md#t060)、[`initSlots_sum`](SIGNATURES.md#t061)、[`initSlots_card`](SIGNATURES.md#t062)、[`ordered_sum`](SIGNATURES.md#t063)、[`strict_prefix_saturated`](SIGNATURES.md#t064)、[`strict_break_variance`](SIGNATURES.md#t065)

**[BudgetProfile](PermR107Core/BudgetProfile.lean)** · 8 条

- 引理 3(b) · (8E) 排序、校正斜率与分段求和　[`ordered_monotone`](SIGNATURES.md#t066)、[`marginal_variance_comparison`](SIGNATURES.md#t067)、[`strict_break_max`](SIGNATURES.md#t068)、[`profStep_sum`](SIGNATURES.md#t069)、[`profStep_variance`](SIGNATURES.md#t070)、[`segment_variance`](SIGNATURES.md#t071)
- 引理 3(b) · (8E) 与最大坐标　[`defect_profile_marginal`](SIGNATURES.md#t072)
- 引理 3(c) · 均匀边际或整数秩缺口　[`uniform_marginal_dichotomy`](SIGNATURES.md#t073)

**[MasterBudget](PermR107Core/MasterBudget.lean)** · 8 条

- 命题 1 · (endprice) 块配对实际费用　[`PairedBlocks.joint_le`](SIGNATURES.md#t074)、[`PairedBlocks.cost_le`](SIGNATURES.md#t075)、[`PairedBlocks.price_le`](SIGNATURES.md#t076)
- 引理 2 · (107-12)、(107-13) 从配对与投影取界　[`layer_projection_bound`](SIGNATURES.md#t077)、[`blockwise_lowrank_from_pairing`](SIGNATURES.md#t078)
- 命题 1 · (masterA) 特征零域坐标形式　[`master_weighted_budget`](SIGNATURES.md#t079)
- 引理 3(a,b) · 论文的两个精确端点、取整与分段 (8E)　[`degree_window`](SIGNATURES.md#t080)、[`capacity_to_profile`](SIGNATURES.md#t081)

### 安全截断、Jacobi 极值与配对收费

**[Tangent](PermR107Core/Tangent.lean)** · 5 条

- 命题 3 · (107-1) 接触恒等式、逐点及期望估计　[`tangent_identity`](SIGNATURES.md#t082)、[`tangent_majorant`](SIGNATURES.md#t083)、[`tangent_expectation`](SIGNATURES.md#t084)、[`quadratic_moments`](SIGNATURES.md#t085)、[`tangent_bound`](SIGNATURES.md#t086)

**[Truncation](PermR107Core/Truncation.lean)** · 5 条

- 命题 3 · (107-1)　[`contact_constant`](SIGNATURES.md#t087)、[`safe_quadratic_truncation`](SIGNATURES.md#t088)
- 命题 3 · (107-2)　[`safe_quadratic_four`](SIGNATURES.md#t089)
- 命题 3 · (107-2) 后的全商单调性　[`D4_ratio_mono`](SIGNATURES.md#t090)、[`full_quotient_monotonicity`](SIGNATURES.md#t091)

**[Paired](PermR107Core/Paired.lean)** · 11 条

- §5 · (32c) 前的正定二次型与单位方形　[`L22_ge_one`](SIGNATURES.md#t092)、[`pair_factor`](SIGNATURES.md#t093)、[`dual_factor`](SIGNATURES.md#t094)、[`unit_square_dual`](SIGNATURES.md#t095)、[`pair_cauchy`](SIGNATURES.md#t096)、[`paired_psd`](SIGNATURES.md#t097)
- §5 · (32c) 中心化　[`centered_norm_reduction`](SIGNATURES.md#t098)
- §5 · (32c) 精确最大值、取等与加权合并　[`charge_id`](SIGNATURES.md#t099)、[`paired_charge_32c`](SIGNATURES.md#t100)、[`charge_attained`](SIGNATURES.md#t101)、[`paired_cost`](SIGNATURES.md#t102)

**[JacobiRoots](PermR107Core/JacobiRoots.lean)** · 13 条

- 命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性　[`Jacobi.L_pos`](SIGNATURES.md#t103)、[`Jacobi.F_L`](SIGNATURES.md#t104)、[`Jacobi.F_factor`](SIGNATURES.md#t105)、[`Jacobi.L_sub_pos`](SIGNATURES.md#t106)、[`Jacobi.F_pos_iff`](SIGNATURES.md#t107)、[`Jacobi.B_at_a`](SIGNATURES.md#t108)、[`Jacobi.gap_right`](SIGNATURES.md#t109)、[`Jacobi.gap_past_root`](SIGNATURES.md#t110)、[`Jacobi.unique_gap_root`](SIGNATURES.md#t111)、[`Jacobi.root_iff`](SIGNATURES.md#t112)、[`Jacobi.jacobi_root_unique`](SIGNATURES.md#t113)、[`Jacobi.L_zero`](SIGNATURES.md#t114)、[`Jacobi.zero_root_unique`](SIGNATURES.md#t115)

**[JacobiBranches](PermR107Core/JacobiBranches.lean)** · 5 条

- 命题 4(b,c) · 负斜率及正边界向零斜率分支的归约　[`Jacobi.gap_identity`](SIGNATURES.md#t116)、[`Jacobi.lt_zero_root`](SIGNATURES.md#t117)、[`Jacobi.negative_slope_branch`](SIGNATURES.md#t118)、[`Jacobi.boundary_zero_branch`](SIGNATURES.md#t119)、[`Jacobi.star_root`](SIGNATURES.md#t120)

**[JacobiLaws](PermR107Core/JacobiLaws.lean)** · 7 条

- 命题 4 · 可行矩、互补松弛与接触　[`Jacobi.ExactLaw.feasible`](SIGNATURES.md#t121)、[`Jacobi.Feasible.residual`](SIGNATURES.md#t122)、[`Jacobi.Feasible.lower_skew`](SIGNATURES.md#t123)、[`Jacobi.Feasible.upper_skew`](SIGNATURES.md#t124)、[`Jacobi.exact_tangent_optimum`](SIGNATURES.md#t125)、[`Jacobi.upper_contact`](SIGNATURES.md#t126)、[`Jacobi.lower_contact`](SIGNATURES.md#t127)

**[JacobiQuadrature](PermR107Core/JacobiQuadrature.lean)** · 5 条

- 命题 4(a) · (107-4)、(107-5) 三节点求积与再生核　[`Jacobi.low_roots`](SIGNATURES.md#t128)、[`Jacobi.weights_three`](SIGNATURES.md#t129)、[`Jacobi.quadrature_three`](SIGNATURES.md#t130)、[`Jacobi.root_parameters`](SIGNATURES.md#t131)、[`Jacobi.kernel_poly`](SIGNATURES.md#t132)

**[JacobiThree](PermR107Core/JacobiThree.lean)** · 3 条

- 命题 4(a,b) · (107-5) 三原子最优性　[`Jacobi.upper_atom_weight`](SIGNATURES.md#t133)、[`Jacobi.exact_jacobi_extremality`](SIGNATURES.md#t134)、[`Jacobi.zero_slope_extremality`](SIGNATURES.md#t135)

**[JacobiTwo](PermR107Core/JacobiTwo.lean)** · 9 条

- 命题 4(c) · 双原子可行性、唯一性与边界最优性　[`Jacobi.two_exact`](SIGNATURES.md#t136)、[`Jacobi.boundary_atoms`](SIGNATURES.md#t137)、[`Jacobi.negative_endpoint`](SIGNATURES.md#t138)、[`Jacobi.feasible_iff`](SIGNATURES.md#t139)、[`Jacobi.fair_atoms`](SIGNATURES.md#t140)、[`Jacobi.boundary_support`](SIGNATURES.md#t141)、[`Jacobi.boundary_unique`](SIGNATURES.md#t142)、[`Jacobi.boundary_nonpositive`](SIGNATURES.md#t143)、[`Jacobi.boundary_positive`](SIGNATURES.md#t144)

**[JacobiSpectral](PermR107Core/JacobiSpectral.lean)** · 6 条

- 命题 4(a) · 3 × 3 Jacobi 正交特征基与首坐标谱测度　[`Jacobi.ExactLaw.cross`](SIGNATURES.md#t145)、[`Jacobi.basisRows_orthogonal`](SIGNATURES.md#t146)、[`Jacobi.node_recurrence`](SIGNATURES.md#t147)、[`Jacobi.eigenbasis`](SIGNATURES.md#t148)、[`Jacobi.spectral_law`](SIGNATURES.md#t149)、[`Jacobi.spectral_attainment`](SIGNATURES.md#t150)

**[JacobiMeasure](PermR107Core/JacobiMeasure.lean)** · 11 条

- 命题 4 · 从有限原子到 Borel 概率律　[`Jacobi.integrable_atoms`](SIGNATURES.md#t151)、[`Jacobi.integral_atoms`](SIGNATURES.md#t152)、[`Jacobi.Feasible.measure`](SIGNATURES.md#t153)
- 命题 4 · 任意概率律的矩条件及可行性　[`Jacobi.Moments.quadratic`](SIGNATURES.md#t154)、[`Jacobi.Moments.residual`](SIGNATURES.md#t155)、[`Jacobi.Moments.skew`](SIGNATURES.md#t156)、[`Jacobi.measure_feasible_iff`](SIGNATURES.md#t157)
- 命题 4 · 边界刚性及一般概率律的最大值　[`Jacobi.Moments.boundary_support`](SIGNATURES.md#t158)、[`Jacobi.Moments.boundary_unique`](SIGNATURES.md#t159)、[`Jacobi.Moments.tangent_upper`](SIGNATURES.md#t160)、[`Jacobi.Sharp.measure_maximum`](SIGNATURES.md#t161)

**[Jacobi](PermR107Core/Jacobi.lean)** · 6 条

- 命题 4(a–c) · (107-4)、(107-5) 全分支合并　[`Jacobi.three_opt`](SIGNATURES.md#t162)、[`Jacobi.slack_opt`](SIGNATURES.md#t163)、[`Jacobi.delta_nonneg`](SIGNATURES.md#t164)、[`Jacobi.proposition_four`](SIGNATURES.md#t165)
- 命题 4 · anti_bug 两个精确实数最大值　[`Jacobi.jacobi_maximum_6_625`](SIGNATURES.md#t166)、[`Jacobi.jacobi_maximum_73_64`](SIGNATURES.md#t167)

**[SafeTruncation](PermR107Core/SafeTruncation.lean)** · 8 条

- 命题 3 · Hermitian 矩阵归一化迹版 (107-1)、(107-2)　[`trace_function_sq`](SIGNATURES.md#t168)、[`safe_quadratic_matrix`](SIGNATURES.md#t169)、[`safe_quadratic_four_matrix`](SIGNATURES.md#t170)
- §5 · (32c) 同一测试的对偶内积、中心化和收费　[`dual_sum`](SIGNATURES.md#t171)、[`centered_pair_test`](SIGNATURES.md#t172)、[`paired_test_charge`](SIGNATURES.md#t173)
- §5 · (32c) 正定性与矩阵半正定序　[`pairMatrix_posDef`](SIGNATURES.md#t174)、[`paired_loewner`](SIGNATURES.md#t175)

### 谱移位、迹耦合与偏度

**[SpectralShiftAndCoupling](PermR107Core/SpectralShiftAndCoupling.lean)** · 53 条

- 附录 B · 引理 7 (H) 标量与非交换压缩　[`Shift.cutoff_gt_one`](SIGNATURES.md#t176)、[`Shift.rem_nonneg`](SIGNATURES.md#t177)、[`Shift.clipped`](SIGNATURES.md#t178)、[`Shift.noncommutative_spectral_shift`](SIGNATURES.md#t179)、[`Shift.shift_cfc`](SIGNATURES.md#t180)
- 附录 B · (107-8) 四阶迹耦合　[`Shift.trace_spectral_power`](SIGNATURES.md#t181)、[`Shift.fourth_trace_coupling`](SIGNATURES.md#t182)
- 附录 B · (107-7) 输入至 (107-9)　[`Shift.couple_walks`](SIGNATURES.md#t183)、[`Shift.coupled_truncation`](SIGNATURES.md#t184)
- 引理 7 · (I) 两种余项估计　[`Shift.tail_secant`](SIGNATURES.md#t185)、[`Shift.weighted_square_sum`](SIGNATURES.md#t186)、[`Shift.remainder_trace`](SIGNATURES.md#t187)
- Segment 5 · (K) 双均值与正部平方扣减　[`Shift.two_mean_centering`](SIGNATURES.md#t188)、[`Shift.positive_part_refund`](SIGNATURES.md#t189)、[`Shift.centered_norm_refund`](SIGNATURES.md#t190)
- Segment 5 · 移位阈值　[`Shift.shifted_threshold`](SIGNATURES.md#t191)、[`Shift.shifted_threshold_identity`](SIGNATURES.md#t192)
- Segment 5 · (M) 加权最大化与舍入　[`Shift.maximize_quadratic`](SIGNATURES.md#t193)、[`Shift.weighted_maximization`](SIGNATURES.md#t194)、[`Shift.rounded_weight`](SIGNATURES.md#t195)、[`Shift.weighted_maximization_full`](SIGNATURES.md#t196)
- §6 · (skew1)　[`Shift.skewness_one`](SIGNATURES.md#t197)、[`Shift.skewness_one_matrix`](SIGNATURES.md#t198)
- §6 · 对称平方嵌入至 (31-32a)　[`Shift.SymSquare.rows`](SIGNATURES.md#t199)、[`Shift.SymSquare.frobenius`](SIGNATURES.md#t200)、[`Shift.SymSquare.cubic`](SIGNATURES.md#t201)、[`Shift.SymSquare.project`](SIGNATURES.md#t202)、[`Shift.SymSquare.skewness`](SIGNATURES.md#t203)
- 附录 B · (G) 均匀边际　[`Shift.SymSquare.uniform_cross`](SIGNATURES.md#t204)、[`Shift.SymSquare.uniform_skewness`](SIGNATURES.md#t205)
- §6 · (31-32a) 网格尺度　[`Shift.SymSquare.scaled_skewness`](SIGNATURES.md#t206)
- 引理 7 · 非交换谱基重叠及矩阵版 (I)　[`Shift.τ_cfc`](SIGNATURES.md#t207)、[`Shift.τ_sub_one_sq`](SIGNATURES.md#t208)、[`Shift.norm_row`](SIGNATURES.md#t209)、[`Shift.norm_col`](SIGNATURES.md#t210)、[`Shift.overlap_left`](SIGNATURES.md#t211)、[`Shift.overlap_right`](SIGNATURES.md#t212)、[`Shift.unitary_hs`](SIGNATURES.md#t213)、[`Shift.to_diagonal_left`](SIGNATURES.md#t214)、[`Shift.to_diagonal_right`](SIGNATURES.md#t215)、[`Shift.overlap_hs`](SIGNATURES.md#t216)、[`Shift.remainder_trace_matrix`](SIGNATURES.md#t217)
- Segment 5 · 矩阵版 (K)　[`Shift.qdiag_bounds`](SIGNATURES.md#t218)、[`Shift.τ_test`](SIGNATURES.md#t219)、[`Shift.cfc_product`](SIGNATURES.md#t220)、[`Shift.cfc_compl`](SIGNATURES.md#t221)、[`Shift.τ_paired`](SIGNATURES.md#t222)、[`Shift.two_mean_centering_matrix`](SIGNATURES.md#t223)
- 附录 B · 矩阵版 (107-9)　[`Shift.τ_power`](SIGNATURES.md#t224)、[`Shift.coupled_truncation_matrix`](SIGNATURES.md#t225)、[`Shift.coupled_walk_truncation`](SIGNATURES.md#t226)
- 附录 B · 矩阵版 (G)　[`Shift.uniform_skewness_matrix`](SIGNATURES.md#t227)
- Segment 5 · 联合 (H) 和移位阈值　[`Shift.shifted_threshold_global`](SIGNATURES.md#t228)

### 有理验证与 Rademacher 矩

**[DirectedRoots](PermR107Core/DirectedRoots.lean)** · 7 条

- 附录 C · root 有向整数平方根及网格见证　[`scale_pos`](SIGNATURES.md#t229)、[`root_lo_nonneg`](SIGNATURES.md#t230)、[`root_le_up`](SIGNATURES.md#t231)、[`root_lo_sound`](SIGNATURES.md#t232)、[`root_up_sound`](SIGNATURES.md#t233)、[`root_enclosure`](SIGNATURES.md#t234)、[`root_grid`](SIGNATURES.md#t235)

**[RationalChecks](PermR107Core/RationalChecks.lean)** · 4 条

- 附录 C · tangent 与 (107-1) 降分母的可靠性　[`tangent_cert_sound`](SIGNATURES.md#t236)、[`tangent_cert_bound`](SIGNATURES.md#t237)
- 附录 C · joint_cost 与 (32c) 舍入可靠性　[`roundedCharge_sound`](SIGNATURES.md#t238)、[`joint_cost_cert_sound`](SIGNATURES.md#t239)

**[Regression](PermR107Core/Regression.lean)** · 6 条

- 附录 C · anti_bug 三个 C-01 反例的有理夹逼　[`anti_bug_001`](SIGNATURES.md#t240)、[`anti_bug_01`](SIGNATURES.md#t241)、[`anti_bug_05`](SIGNATURES.md#t242)
- 附录 C · anti_bug 的 Jacobi 矩、特征向量、权重和四次式　[`jacobi_6_625`](SIGNATURES.md#t243)、[`jacobi_73_64`](SIGNATURES.md#t244)、[`jacobi_wrong_price`](SIGNATURES.md#t245)

**[RationalKernel](PermR107Core/RationalKernel.lean)** · 5 条

- 附录 C · joint_cost 根式与 (32c) 的二次型　[`jointRad_eq`](SIGNATURES.md#t246)
- 附录 C · 受污染根式的拒绝与精确两原子反例　[`mismatch_rejected`](SIGNATURES.md#t247)、[`wrong_two_point`](SIGNATURES.md#t248)、[`C01.sign_failure`](SIGNATURES.md#t249)、[`anti_bug`](SIGNATURES.md#t250)

**[Rademacher](PermR107Core/Rademacher.lean)** · 18 条

- §7.2 · 公平符号的条件平均与零点质量　[`Rademacher.avg_zero`](SIGNATURES.md#t251)、[`Rademacher.avg_succ`](SIGNATURES.md#t252)、[`Rademacher.avg_add`](SIGNATURES.md#t253)、[`Rademacher.avg_scale`](SIGNATURES.md#t254)、[`Rademacher.avg_nonneg`](SIGNATURES.md#t255)、[`Rademacher.avg_parity`](SIGNATURES.md#t256)、[`Rademacher.discrete_parts`](SIGNATURES.md#t257)
- §7.2 · 一至七阶奇绝对矩更新　[`Rademacher.abs_parts`](SIGNATURES.md#t258)、[`Rademacher.zero_mass`](SIGNATURES.md#t259)、[`Rademacher.step1`](SIGNATURES.md#t260)、[`Rademacher.step3`](SIGNATURES.md#t261)、[`Rademacher.step5`](SIGNATURES.md#t262)
- §7.2 · 归一化奇矩递推、奇偶闭式与全阶上界　[`Rademacher.step7`](SIGNATURES.md#t263)、[`Rademacher.abs_pos`](SIGNATURES.md#t264)、[`Rademacher.normalized_step`](SIGNATURES.md#t265)、[`Rademacher.odd_moment_recurrence`](SIGNATURES.md#t266)、[`Rademacher.odd_moment_formula`](SIGNATURES.md#t267)、[`Rademacher.odd_moment_bounds`](SIGNATURES.md#t268)
