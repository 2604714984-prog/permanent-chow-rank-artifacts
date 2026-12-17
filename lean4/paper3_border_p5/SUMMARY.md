# Paper 5 · ERR-P5B-LEAN

**STATUS: COMPLETE**

在本隔离库内，Lean 已从原有多项式表和 Zariski 闭包定义证明五阶永久式的边界 Chow 秩、普通 Chow 秩和按列嵌入的边界张量秩均为 16。原稿中 `ERR-P5B-LEAN` 对应的假设不再出现在最终定理中。全部结论的命名空间为 `PermR90P5Border.Rank`。

## 可复用的定理

导入 `PermR90P5Border` 即可使用 [UnconditionalP5.lean](PermR90P5Border/UnconditionalP5.lean) 中的四条定理。以下列出完整类型，省略证明项。

```lean
variable {K L : Type*} [Field K] [Field L]

theorem not_border_fifteen [CharZero L] : ¬ Border L 5 15

theorem border_implies_hasArc [CharZero L] : Border L 5 15 → Five.HasArc

theorem p5_border_unconditional [CharZero K] [CharZero L] [IsAlgClosed L] (φ : K →+* L) :
    AtRank (Border L 5) 16 ∧ AtRank (Ordinary K 5) 16 ∧ AtRank (ColumnBorder L 5) 16

theorem p5_border_fields [CharZero K] [CharZero L] (φ : K →+* L) :
    AtRank (Border L 5) 16 ∧ AtRank (Ordinary K 5) 16 ∧ AtRank (ColumnBorder L 5) 16
```

`not_border_fifteen` 是核心下界。它直接抵达 [Artinian60gt50.lean](PermR90P5Border/Artinian60gt50.lean) 的 `Five.clash`，全程独立于 `p5_reduction` 和 `Five.no_arc`。由这个已证的否定命题消去不可能的前件，得到兼容旧接口的 `border_implies_hasArc`。没有额外构造旧版 `ArcData` 数值记录。指定签名通过原有 `p5_reduction` 导出，较强的 `p5_border_fields` 直接使用新下界和原有上界。

[AllNBorderAndLifting.lean](PermR90P5Border/AllNBorderAndLifting.lean) 中的 `Border`、`Ordinary`、`ColumnBorder` 和 `AtRank` 均原样保留。`ColumnBorder` 使用逐列多线性嵌入。去掉代数闭性后的结论仍针对这里定义的多项式检验闭包。结论范围限于五阶。

## 证明如何对应论文

| 论文环节 | 已核验的 Lean 入口与处理方式 |
|---|---|
| §2 从闭包取弧 | [ValuationArc](PermR90P5Border/ValuationArc.lean) 的 `border_valuation` 把每个至多十五项的表补零到十五项。通用权重和所有物理因子的系数作独立参数。检验多项式给出核包含，再用支配赋值环实现特化。只有总和要求整，所有目标系数一起约化。 |
| 同时极限与维数 | [ValuationLattice](PermR90P5Border/ValuationLattice.lean) 在一般赋值环上用主元消去构造整投影，证明饱和格特殊纤维维数保持。[GenericRanks](PermR90P5Border/GenericRanks.lean) 用行列轴子积的单位子式证明所有所需批同时满秩。 |
| 环面退化 | [TorusLimit](PermR90P5Border/TorusLimit.lean) 的 `SlowParameter` 在新的有理函数域上取复合特化，使原极大理想的元素除以新参数的任意次幂后仍约化为零。[TableTwist](PermR90P5Border/TableTwist.lean) 用永久式的特征标归一化总和。先分离一次坐标与矩形权，再按共同轴的横向次数分级。两次变换都对整张表同时实施。 |
| 互补与影子 | [Batch](PermR90P5Border/Batch.lean) 的 `complementary_hits` 在有限求值网格上极化，用整投影消去整批，只约化总矩阵。[GridShadow](PermR90P5Border/GridShadow.lean) 把实际微分包含送到主元矩形族。[BoardShadow](PermR90P5Border/BoardShadow.lean) 证明双轴影子界。[ChosenArc](PermR90P5Border/ChosenArc.lean) 由此得到九项以内损失至多 12 和 7+8 切分中的低损失一侧。 |
| 两平面与表 2 | [TwoPlane](PermR90P5Border/TwoPlane.lean) 分别提升两个平面的消去泛函，其乘积排除禁止对角线，省去 Smith 标准形。[TenSieve](PermR90P5Border/TenSieve.lean) 证明至少八个可用矩形迫使两个平面相同且为轴或十字形，使用行列度数剖面和内核判定。[ChosenAxis](PermR90P5Border/ChosenAxis.lean) 再用 100 个图坐标的对称关系排除十字形，并得到各对的非零均匀首项。 |
| §3 局部代数和饱和拉回 | [GraphOrder](PermR90P5Border/GraphOrder.lean) 取图坐标在赋值环直积中生成的未饱和子代数，按扩张极大理想取商。有限无挠模经平坦性得自由性，插值给出精确维数。[OrderGrading](PermR90P5Border/OrderGrading.lean) 从求值行空间取得分次投影。[QuadraticPull](PermR90P5Border/QuadraticPull.lean) 的 `C_rank` 给出维数 $10p$，[AxisConstants](PermR90P5Border/AxisConstants.lean) 给出 $10p\le c+(p-1)s$ 及取等时的包含关系。 |
| 三个分支 | [Classify](PermR90P5Border/Classify.lean) 的 `classify` 与 [MixedUniform](PermR90P5Border/MixedUniform.lean) 处理常规情形。唯一例外是五项、$s=11,c=6$。[AxisEquality](PermR90P5Border/AxisEquality.lean) 取严格上三角投影核中的非零对角矩阵，利用一个非零对角元得到所需乘积为零，再沿实际四项子批的满射下降。 |
| 三次上界与最终矛盾 | [CubicSaturation](PermR90P5Border/CubicSaturation.lean) 用整投影和对偶矩证明有序三次空间的饱和等式。[SquareZero](PermR90P5Border/SquareZero.lean) 直接控制单位与生成元张成空间的维数，无需假定所有十项代数均无三次项。[AxisDescent](PermR90P5Border/AxisDescent.lean) 的 `exclude` 在同一个 5+10 切分上先得五项侧三次交维至多 10，迫使十项侧二次损失恰为 10，再得后者三次交维至少 60 且至多 50。 |

这条证明采用一般赋值环和两次一参数特化，直接证明所需下界。没有额外声称已在 Lean 中构造离散赋值环、证明完整的 Smith 维数公式，或逐行复现表 2 的轨道计数。上述替代论证均以原始秩谓词为起点。

## 构建与验收

| 项目 | 实测结果 |
|---|---|
| 工具链 | Lean 4.36.0，mathlib v4.36.0 本地预构建包 |
| 隔离库源码 | 49 个 Lean 文件，含 48 个库模块和 1 个独立审计驱动。48 个模块含原 4 个证明文件、新增 43 个证明文件和 1 个聚合入口 |
| 源码定理 | 1,007 条显式 `theorem`，其中原有 518 条、新增 489 条，计入 7 条行首带属性的声明 |
| 构建 | `lake build` 成功，Lake 共报告 5,222 个任务，包含依赖项 |
| 内核检查 | 2,924 / 2,924 个不同声明通过回放，2,924 / 2,924 个完成公理依赖遍历。其中 2,152 个内核定理含自动辅助证明，另有 772 个其他声明 |
| 公理 | 依赖并集恰为 `propext`、`Classical.choice`、`Quot.sound`。四个公开结果的 `#print axioms` 分别得到同一三项 |
| 禁用项 | 项目 Lean 源码中没有占位证明、自定义公理、非安全或部分定义、原生判定。审计同时拒绝不安全、部分、公理类别及白名单外的依赖 |

[审计驱动](PermR90P5Border/AxiomAudit.lean) 显式核对全部模块和四条公开定理，载入私有部分，逐条比较模块原记录与导入后的常量，再在仅含外部依赖的基础环境中调用 Lean 内核回放。原记录有 2,927 条。`subprodVec.eq_1`、`genericBatch.eq_1` 和 `Order.rad.eq_1` 各由两个模块生成，三对记录分别完全相同。按名称去重后为 2,924 条。[完整回放](REPLAY_AUDIT.txt) 中的 `identical|` 行记录相应来源，末行为 `modules=48 replay=2924 verified=2924`。

## 本机离线复现

工作目录为 `D:\perm4_problem\research\manuscripts\hexagon_v1_20261216\formalization_upgrades\lean4_paper5_border_p5_full`。[Lake 配置](lakefile.toml) 直接指向 `.lake/packages/mathlib`，[清单](lake-manifest.json) 把其余八个传递依赖也固定为本地路径。保留该清单和已预构建的 `.lake/packages`。下列 PowerShell 命令在该目录的独立非交互进程中执行，工具链直接取自已安装的版本。

```powershell
$env:OMP_NUM_THREADS = '1'
$env:LEAN_NUM_THREADS = '2'
$env:TEMP = (Join-Path (Get-Location).Path '.lake')
$env:TMP = $env:TEMP
$env:PATH = "$HOME\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:WINDIR\System32"
$env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
$env:LAKE_NO_CACHE = '1'
lake build
if ($LASTEXITCODE -ne 0) { throw 'Lake build failed' }
lake env lean PermR90P5Border/AxiomAudit.lean *> REPLAY_AUDIT.txt
if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
Get-Content -LiteralPath REPLAY_AUDIT.txt -Tail 1
```

本次仅在指定副本内写入。原形式化库、论文、根交接和其他研究目录保持原状。本记录仅说明此副本的形式验证结果。

