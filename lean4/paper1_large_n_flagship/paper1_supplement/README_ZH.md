# Paper 1 的 Lean 4 复验指南

[英文稿](https://hexagonmath.org/2612.02828) · [逐项证明与源码](PROOFS.md) · [表格](PROOFS.tsv) · [结构化对照](SEMANTICS.json) · [英文指南](README.md)

## 主定理

[Paper1.Paper.statement](RProduct.lean#L112) 在固定类型宇宙后，先选取阈值，再量化特征零域、阶数与有限指标族。每个齐次线性因子允许使用矩阵的全部格子，因子可混合、重复、成比例、线性相关或为零，权重也可为零。等号情形中需要的非零性由证明推出。

- 定理 1 给出所有 \(n\ge2\) 的 \(2^{n-1}\) 项上界以及充分大阶的最短长度。标量下界见 [Paper1.independent_rank](PAligned.lean#L15)。
- 定理 2 从[等长标量恒等式](PAligned.lean#L23)得到完整符号族。[products](RProduct.lean#L14) 对选定子族只要求乘积等式，方向和行单位为全族共享。[recover_slots](RProduct.lean#L29) 在 \(n>0\) 时恢复槽置换、单位及其乘积，对子族外没有附加条件。[line_iff](RProduct.lean#L61)、[complete_iff](RProduct.lean#L52) 和 [weighted_iff](RProduct.lean#L80) 保留英文的见证条件。[weightedProducts](RProduct.lean#L72) 对每套双射表示给系数公式，并对固定有序乘积族证明系数唯一。
- 定理 3 只需要一阶导空间的包含。长度取等时，各项非零，符号族完整，\(\Delta=\delta=n-1\)。[includeRelations](RProduct.lean#L92) 将各个实际像的包含 \(Y_i\subseteq T_i\) 限制到两个求和映射的核上。[all_relations](RProduct.lean#L104) 证明该包含为双射。单项中作用为零的参数在像中只贡献零元素。

[Paper1.aligned](PAligned.lean#L33) 先从标量等式证明定理 1、2，随后接入[覆盖定理](PStatements.lean#L72)。[Paper1.paper_one](PConclusions.lean#L73) 先证覆盖。重放比较了这两条联合声明的宇宙参数和类型。两者都要求 \(3\le B\le M=W\)，前者选 \(B=N_T\)、\(M=W=\max(N_T,\text{Passage.start})\)。[Paper1Check.thresholds](PStatements.lean#L52) 对冻结库选定的阈值证明 \(16\le N_T\le N_M=N_W\)。两条路线可以选不同的充分阈值。

标量证明从[删零项](PShort.lean#L16)起，依次使用[同一顺序](PArrange.lean)、[实际读数](PTransport.lean)、[标量投影](PHigh.lean#L87)、[缺口和费用界](PMark.lean)、[子族配对与分段秩界](PScalarBandPair.lean#L172)、[全族配对](PTail.lean#L20)和[尾部输入](PTailMaps.lean#L127)。[等号推导](PDirect.lean#L45)连续使用放松与未放松的高度估计，给出[隔离与关联](PScalarOrder.lean#L255)、[完整性](PDirectEquality.lean#L22)和[系数](PDirectEquality.lean#L63)。另有[双端取小](PScalarMin.lean#L77)和[分段不等式](PScalarBandBounds.lean#L21)核对英文中的加强估计。

## 需要单独检查的边界

| 引理 | 形式化入口和适用范围 |
|---|---|
| 4、8 | [独立抽样](LSampling.lean#L32)与[不放回抽样](LSampling.lean#L64)都包括零偏差阈值。[固定一个槽](LSampling.lean#L75)可能令子层参数增加一，[子层均值](LSampling.lean#L82)使用子层自己的参数。 |
| 13 | [cross_bounds](LDiagonal.lean#L57) 对同一个子空间证明一般维数下界、两个比例推论和五次吸收。 |
| 21 | [even_both](LCenter.lean#L61) 在固定归一化分母下对两个层中心估计偶数项。[output_four](RProduct.lean#L149) 的精确算例给出 \(1,7/6,-1/6\)，无需窗口假设。 |
| 33 | [small_slice_influence](LJohnson.lean#L11) 用谱隙处理小尺寸。[transposition_influence](LJohnson.lean#L49) 使用整层有向退出率，给出与尺寸无关的正下界。 |
| 81、82 | [diagonal_lower](LDiagonal.lean#L16) 只用下界构造和核包含。[tangent_dimensions](LDiagonal.lean#L29) 随后使用独立上界，推导维数相等、自然包含双射及联合像维数。 |

## 四阶二阶导覆盖

[Paper1.exact_seven_raw](PExact.lean#L31) 在任意特征零域上证明最小值为七，不调用任一大阶主定理。四阶指四行四列的 permanent，二阶指导数阶数。

| 推导 | 形式化入口 |
|---|---|
| 全部有序二阶偏导含重复坐标，与全部二次算子的作用有同一像。欧拉恒等式用于二次算子符号 | [D2 与 Cover](PCore.lean#L13)、[second_eq](PBoard.lean#L30) |
| 输出次数 \(q\le n-2\) 时删去一个符号项，导数空间的和不变 | [deletion_identity](PDeletion.lean#L41)、[deletion_polars](PDeletion.lean#L121) |
| 在 \(n=4,q=2\) 得七项覆盖 | [deletion_cover](PDeletion.lean#L146)、[upper_by_deletion](PDeletion.lean#L163) |
| 目标维数 36，每一乘积的像至多六维 | [perm_four_dim](PBoard.lean#L60)、[term_second_le](PProducts.lean#L33)、[pairSpan_bound](PProducts.lean#L46) |
| 若至多六项，则每个像等于对应的二槽子积空间 | [saturation_each](PProducts.lean#L70) |
| 非零子积的一阶导秩至多 2，目标内任意非零元的一阶导秩至少 4 | [saturation](PProducts.lean#L97)、[perm_four_rank](PBoard.lean#L79)、[lower](PExact.lean#L14) |

## 证据与限制

[基线重放](clean-baseline.json) 从源码编译 660 个冻结库模块和 96 个补充模块。再用这批新编译的文件编译另外 4 个补充模块（补充工程共 100 个模块），对 760 个模块[联合重放](replay.txt.gz)。两次记录中原 756 个模块的声明、公理、辅助项和项目内依赖记录一致。冻结库里的 `AxiomAudit.lean` 是核验入口，未计入 660 个模块。

[重放统计](checks.json) 记录内核通过 17,094 条项目声明，其中原工程 15,345 条、补充工程 1,749 条。新增四个模块中有 12 条公开定理。另有 40 个编译器辅助项单列，全部 628 条公开补充定理及被审查的主入口都不依赖它们。允许的基础公理为 `propext`、`Classical.choice` 和 `Quot.sound`。源码检查还排除了占位证明、自定义公理和原生判定捷径。

[索引核验](alignment.json) 将 97 项论证中的 997 处源码引用定位到 874 个不同的已重放声明，区分主线依赖与单独证明。英文证明的前提、量词和推导通过逐项阅读核对。内核验证形式命题和证明，不验证自然语言与形式命题的等价性。此次使用锁定的 Lean 和 Mathlib 4.36.0，未重新验证编译器及全部外部依赖。

此包未给出充分阈值的具体数值，也未纳入独立伴随稿的 \(3\le n\le10\) 结果。合并那篇稿件后，普通精确 Chow 秩仍留有 \(11\le n<N_M\) 的缺口。四阶的七项结果限于二阶导覆盖。边界 Chow 秩和正特征结论不在本包内。

## 本地复验

使用 Python 3.9 以上版本、Git、elan 和固定的 Lean 4.36.0。从当前补充目录开始，首次安装时先获取依赖及 Mathlib 缓存。

```sh
cd ../lean4_exit1
lake exe cache get
cd ../paper1_supplement
python -I -B verify.py --jobs 7
python -I -B check_index.py --lean-only
```

[verify.py](verify.py) 在临时目录从源码重建并重放，可用 `--work-dir <目录>` 指定父目录。[check_index.py](check_index.py) 复核存档证据。独立索引模式仅需两个同级 Lean 目录。完整解压后可在本目录执行下列命令。论文位置不同可加 `--manuscript-dir <路径>`。有理数上的整数消元仅核对七项构造。

```sh
python -I -B check_index.py
python -I -B ../../../scripts/paper1_order_four/order_four.py
```
