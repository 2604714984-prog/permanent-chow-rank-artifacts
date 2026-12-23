# Paper 1 英文证明与 Lean 4 逐项对照

[英文复验指南](README.md) · [英文 PDF](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.pdf) · [表格](PROOFS.tsv) · [结构化审阅](SEMANTICS.json)

按 Forum 版顺序列出 83 个引理、1 个命题、3 个定理、7 个例子和 3 处正文论证。例子和正文论证的陈述与证明共用同一行段。

“吻合”指直接对应。“分步推出”指组合多条声明得到结论。“已核对”指已核查下列条件和推导，具体范围见各项说明。角色只描述依赖关系。“独立”也包括在正文主线之外另证的更一般版本和边界情形。

源码标签 `文件名.声明名` 仅为文件定位简写，并非 Lean `#check` 全限定名；需要执行 `#check` 时请打开对应文件查看 `namespace`，或参考 `README.md` 与 `checks.json`。括号标出重放依赖图中的路径，含类型与定义依赖。标量指定理 1、2，覆盖指定理 3，四阶指二阶导覆盖最小值，联合指乘积见证形式的联合声明，独立指这些路径之外的证明。

## 引言删项　Deleting one sign

[英文原文 163-188](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L163) · 本次核对为**分步推出**

**前提与范围**　特征零域，n≥2，任取一个固定删去的符号，列集大小 q 满足 q+2≤n。导数阶是 n−q。

**推导**　deletion_identity 对缺失的自由行翻号，deletion_span 与 deletion_polars 分别处理单个列集和全体子积。read_omission 用同一代入同时隔离符号与缺列。first_not_covered 证明每个第一行偏导都丢失。

**补充证明**　[`PDeletion.deletion_identity`](PDeletion.lean#L41)（四阶） · [`PDeletion.deletion_span`](PDeletion.lean#L62)（四阶） · [`PDeletion.deletion_polars`](PDeletion.lean#L121)（四阶） · [`PDeletion.deletion_cover`](PDeletion.lean#L146)（四阶） · [`PDeletionFirst.omission_independent`](PDeletionFirst.lean#L65)（独立） · [`PDeletionFirst.first_not_covered`](PDeletionFirst.lean#L89)（独立） · [`PDeletionFirst.read_omission`](PDeletionFirst.lean#L29)（独立）

## 例 1　Deleting one sign at $n=3$, $q=1$

[英文原文 190-217](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L190) · 本次核对为**分步推出**

**前提与范围**　n=3 的四个符号和任意一列。二次子积取前两列，∂₁₃ 对应零起下标 (0,2)。

**推导**　relation 计算单列关系，second_preserved 给任删一个的二阶导总空间。four_reads、four_orthogonal 验四个字符。quad_independent 实际限制联合独立族，partial13 与 first_not_covered_three 验丢失的具体一阶导。

**补充证明**　[`PThree.weights`](PThree.lean#L31)（独立） · [`PThree.relation`](PThree.lean#L40)（独立） · [`PThree.four_reads`](PThree.lean#L63)（独立） · [`PThree.quad_independent`](PThree.lean#L89)（独立） · [`PThree.second_preserved`](PThree.lean#L93)（独立） · [`PThree.partial13`](PThree.lean#L102)（独立） · [`PDeletionFirst.first_not_covered_three`](PDeletionFirst.lean#L120)（独立） · [`PThree.four_orthogonal`](PThree.lean#L81)（独立）

## 定理 1　Exact rank

[英文原文 290-303](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L290) · [证明 4867-4882](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4867) · 本次核对为**已核对**

**前提与范围**　任意特征零域和任意全矩阵齐次线性因子，m 可以为零。下界仅对 n≥N_M，上界对所有 n≥2。

**推导**　ordinary_iff 用全一权把无权展开写成加权展开，反方向用第一槽吸收权重。scalar_lower 先 trim 再以同一前驱运行两端配对和费用估计，independent_rank 与 upper_all 合成 IsLeast。aligned 选 M=max(N_T, Passage.start)。

**补充证明**　[`PConclusions.ordinary_iff`](PConclusions.lean#L32)（标量） · [`PConclusions.upper_all`](PConclusions.lean#L42)（标量） · [`PScalarLower.scalar_lower`](PScalarLower.lean#L27)（标量） · [`PAligned.independent_rank`](PAligned.lean#L15)（标量） · [`PAligned.aligned`](PAligned.lean#L33)（联合） · [`PShort.trim`](PShort.lean#L16)（标量） · [`PScalarLower.run`](PScalarLower.lean#L15)（标量） · [`RProduct.statement`](RProduct.lean#L112)（联合）

## 定理 2　Uniqueness with coefficients

[英文原文 326-339](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L326) · [证明 5513-5521](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5513) · 本次核对为**已核对**

**前提与范围**　任意特征零域，n≥N_W=N_M。固定任意有限索引的 G 项标量恒等式，允许系数事前为零。结论的全称量词只要求方向、共同的行单位、双射符号和逐项乘积单位满足多项式等式。

**推导**　run_of_equality 通过最短性排除零贡献。complete_after 恢复整族，coordinates 重新按符号求和，equality 从线性无关得到固定原乘积的系数唯一性。用任一套坐标消因子亦得唯一性。products_iff 把坐标多项式与齐次子空间中的等式互换。recover_slots 在每个选中乘积内部推出槽非零、置换、单位和单位之积。weighted_iff 去除槽数据这一额外输入。statement 对每套乘积见证给系数公式。

**原工程**　[`F4Core.slot_match`](../lean4_exit1/PermExit1/F4Core.lean#L104)（联合）

**补充证明**　[`PScalarLower.run_of_equality`](PScalarLower.lean#L42)（标量） · [`PDirectEquality.equality`](PDirectEquality.lean#L90)（标量） · [`PAligned.independent_weights`](PAligned.lean#L23)（标量） · [`PAligned.aligned`](PAligned.lean#L33)（联合） · [`PDirectEquality.complete_after`](PDirectEquality.lean#L22)（标量） · [`RProduct.products`](RProduct.lean#L14)（联合） · [`RProduct.products_iff`](RProduct.lean#L20)（联合） · [`RProduct.recover_slots`](RProduct.lean#L29)（联合） · [`RProduct.complete_iff`](RProduct.lean#L52)（联合） · [`RProduct.weightedProducts`](RProduct.lean#L72)（联合） · [`RProduct.weighted_iff`](RProduct.lean#L80)（联合） · [`RProduct.statement`](RProduct.lean#L112)（联合）

## 定理 3　First-derivative covers

[英文原文 369-379](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L369) · [证明 6677-6687](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6677) · 本次核对为**已核对**

**前提与范围**　统一 N_T 之后对任意有限族，仅需一阶导像的包含。等长时全部非零。Δ、δ 是各个实际像作外直和后的相加核维数。

**推导**　first_bridge 和 cover_iff 把坐标偏导化为 T0。lowerT 先选提升再限制为非零子族，covered 用等号数据、共同二次核和全族传播。tangent 与 torus 给两个维数。没有给无权覆盖强加标量恒等式。complete_iff 给出只含乘积等式和符号双射的版本。all_relations 将 Y 到 T 的逐项包含限制在两个求和核上，先证单射，再由维数相等证满射。

**原工程**　[`F4Images.tangent_image`](../lean4_exit1/PermExit1/F4Images.lean#L40)（覆盖） · [`F4Images.inclusion`](../lean4_exit1/PermExit1/F4Images.lean#L36)（覆盖） · [`Assembly.lowerT`](../lean4_exit1/PermExit1P3C/Assembly.lean#L3003)（覆盖） · [`MergeUnweighted.covered`](../lean4_exit1/PermExit1/MergeUnweighted.lean#L40)（覆盖） · [`F4_Chi.tangent`](../lean4_exit1/PermExit1/F4_Chi.lean#L142)（覆盖） · [`F4_Chi.torus`](../lean4_exit1/PermExit1/F4_Chi.lean#L123)（覆盖） · [`F4Images.addImages`](../lean4_exit1/PermExit1/F4Images.lean#L63)（覆盖） · [`F4Images.diagonal`](../lean4_exit1/PermExit1/F4Images.lean#L23)（覆盖）

**补充证明**　[`PStatements.cover_iff`](PStatements.lean#L44)（覆盖） · [`PStatements.cover_statement`](PStatements.lean#L72)（覆盖） · [`PConclusions.first_bridge`](PConclusions.lean#L55)（覆盖） · [`PAligned.aligned`](PAligned.lean#L33)（联合） · [`PStatements.firsts`](PStatements.lean#L20)（覆盖） · [`RProduct.complete_iff`](RProduct.lean#L52)（联合） · [`RProduct.all_relations`](RProduct.lean#L104)（联合） · [`RProduct.statement`](RProduct.lean#L112)（联合）

## 二阶特例　Rank two and the exception for the diagonal kernel

[英文原文 397-409](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L397) · 本次核对为**分步推出**

**前提与范围**　n=2 的普通精确秩用特征零。匹配展开的对角作用消失可在任意域计算。

**推导**　sum_first_cover、perm_first_finrank 和 first_cover_lower 比较 4 与 2m。ordinary_rank_two 用通用上界，Matching.two 另给两匹配的显式覆盖和零核维数，解释大阶刚性不能直接用于此例。

**补充证明**　[`PTwo.ordinary_rank_two`](PTwo.lean#L50)（独立） · [`PTwo.vanishing`](PTwo.lean#L83)（独立） · [`PTwo.zero_delta`](PTwo.lean#L94)（独立） · [`PTwo.two`](PTwo.lean#L107)（独立） · [`PTwo.sum_first_cover`](PTwo.lean#L40)（独立） · [`PTwo.perm_first_finrank`](PTwo.lean#L14)（独立） · [`PTwo.first_cover_lower`](PTwo.lean#L22)（独立）

## 例 2　Ideal versus degenerate summands at \(n=4\)

[英文原文 635-693](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L635) · 本次核对为**分步推出**

**前提与范围**　n=4，特征零域。s 为首符号固定的符号向量，d 的每个分量非零，取列取向。重因子的二阶上界不要求其余槽独立或非零。两臂起点的根为零仅用于 F≠0。角点例的四条线性形式按所列顺序取。

**推导**　sign_cell、sign_rectangle、sign_same_row 给出读数和全部六对，sign_full、sign_zero_drop 核实满秩和空前缀等号。repeated_bound 用四个二次字张成。corner_identity、corner_relation 定上界，corner_dim 以五个真实二次算子定下界，corner_coefficients 才推出唯一关系。中层损失按两臂计算。complementary 与 centers 在 n=4 时给两臂校正和 (6−H₂)/6。例末概述适用引理 42 的小入口分支，大入口单独用引理 29。

**补充证明**　[`PSlotExamplesA.sign_full`](PSlotExamplesA.lean#L90)（独立） · [`PSlotLoss.sign_zero_drop`](PSlotLoss.lean#L30)（独立） · [`PSlotExamplesA.repeated_bound`](PSlotExamplesA.lean#L37)（独立） · [`PSlotExamples.corner_ranks`](PSlotExamples.lean#L185)（独立） · [`PSlotExamplesUniqueness.corner_intersection_dim`](PSlotExamplesUniqueness.lean#L76)（独立） · [`PSlotExamplesA.sign_cell`](PSlotExamplesA.lean#L61)（独立） · [`PSlotExamplesA.sign_rectangle`](PSlotExamplesA.lean#L72)（独立） · [`PSlotExamplesA.sign_same_row`](PSlotExamplesA.lean#L81)（独立） · [`PSlotExamples.corner_identity`](PSlotExamples.lean#L34)（独立） · [`PSlotExamples.corner_relation`](PSlotExamples.lean#L66)（独立） · [`PSlotExamples.corner_dim`](PSlotExamples.lean#L173)（独立） · [`PSlotExamplesUniqueness.corner_coefficients`](PSlotExamplesUniqueness.lean#L34)（独立） · [`PSlotExamplesA.second_rank`](PSlotExamplesA.lean#L31)（独立） · [`PPassagePosition.complementary`](PPassagePosition.lean#L48)（标量） · [`PPassagePosition.centers`](PPassagePosition.lean#L65)（标量）

## 引理 1　Two presentations of the derivative space and quadrics on the board

[英文原文 888-907](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L888) · [证明 909-956](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L909) · 本次核对为**分步推出**

**前提与范围**　n≥2，0≤j≤n，特征零域，单个任意槽序列。变量表示可用任意 b 条线性形式，允许相关、重合，表达多项式无齐次性要求。

**推导**　phi_eval、slotMap_mul、act_diag 与 act_detect 给出阶乘对偶，read_surj、read_ker、roots_quot_mk、pair_true、Htrue_complement、root_stable 给出两商、互补秩和乘法。target_ann、board_basis、mem_board_iff 处理理想和共同核。Board.detect_cell、independent_cells、board_rank 用匹配检验给出导数下界。first_rank_of_expression 和 board_variable_count 给出变量数推论，symFirstBound 处理 n 条线性形式。

**原工程**　[`Roots.read_ker`](../lean4_exit1/PermExit1/Roots.lean#L65)（标量、覆盖） · [`Roots.roots_quot_mk`](../lean4_exit1/PermExit1/Roots.lean#L33)（标量、覆盖） · [`Roots.pair_true`](../lean4_exit1/PermExit1/Roots.lean#L104)（标量、覆盖） · [`Roots.Htrue_complement`](../lean4_exit1/PermExit1/Roots.lean#L111)（标量、覆盖） · [`Roots.root_stable`](../lean4_exit1/PermExit1/Roots.lean#L136)（独立） · [`Ideal.target_ann`](../lean4_exit1/PermExit1/Ideal.lean#L202)（标量、覆盖） · [`BoardRank.mem_board_iff`](../lean4_exit1/PermExit1/BoardRank.lean#L134)（标量、覆盖） · [`BoardRank.board_rank`](../lean4_exit1/PermExit1/BoardRank.lean#L149)（标量、覆盖） · [`Target.board_basis`](../lean4_exit1/PermExit1/Target.lean#L330)（标量、覆盖） · [`Slots.phi_eval`](../lean4_exit1/PermExit1/Slots.lean#L92)（标量、覆盖） · [`Slots.slotMap_mul`](../lean4_exit1/PermExit1/Slots.lean#L75)（标量、覆盖、四阶） · [`Differential.act_diag`](../lean4_exit1/PermExit1/Differential.lean#L179)（标量、覆盖、四阶） · [`Differential.act_detect`](../lean4_exit1/PermExit1/Differential.lean#L219)（标量、覆盖） · [`Roots.read_surj`](../lean4_exit1/PermExit1/Roots.lean#L27)（标量、覆盖） · [`BoardRank.detect_cell`](../lean4_exit1/PermExit1/BoardRank.lean#L62)（标量、覆盖、四阶） · [`BoardRank.independent_cells`](../lean4_exit1/PermExit1/BoardRank.lean#L78)（标量、覆盖、四阶） · [`F3Joint.symFirstBound`](../lean4_exit1/PermExit1/F3Joint.lean#L56)（独立）

**补充证明**　[`SAInputs.first_rank_of_expression`](SAInputs.lean#L15)（独立） · [`SAInputs.board_variable_count`](SAInputs.lean#L49)（独立）

## 例 3　Inner and outer radicals for repeated slots

[英文原文 962-974](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L962) · 本次核对为**吻合**

**前提与范围**　n=4，j=2，同一个非零线性形式重复四次。

**推导**　repeated_read、repeated_line 以一非零格的逆作方向，所得六个读数全为 2。repeated_top 的配对值 24 非零，repeated_radicals 依次推出内根 0、外根 5、两商各 1。

**补充证明**　[`PSlotExamplesA.repeated_read`](PSlotExamplesA.lean#L126)（独立） · [`PSlotExamplesA.repeated_top`](PSlotExamplesA.lean#L136)（独立） · [`PSlotExamplesA.repeated_line`](PSlotExamplesA.lean#L141)（独立） · [`PSlotExamplesA.repeated_radicals`](PSlotExamplesA.lean#L165)（独立）

## 引理 2　Common columns

[英文原文 999-1010](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L999) · [证明 1012-1030](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1012) · 本次核对为**分步推出**

**前提与范围**　0≤j≤n，E 是有限标签集且可以为空，i 是新位置。ordinary 的求值域为同一个 Op_j，目标映射取恒等输入。

**推导**　ordinary_ker、realize_read 将商读数还原成实际微分，polarIdentification 以同一阶乘对偶识别两组零化子。trueContact、contact_eq、readings_contact 给 joint rank 和两次核限制，increment 依次对全域、目标核取新增坐标，给出 v、b 与 c 的增量。multiplyLift_readings 保证先前零坐标与目标核不丢失。

**原工程**　[`Polar.polarIdentification`](../lean4_exit1/PermExit1/Polar.lean#L62)（标量、覆盖） · [`Readings.readings_contact`](../lean4_exit1/PermExit1/Readings.lean#L66)（标量、覆盖） · [`Readings.increment`](../lean4_exit1/PermExit1/Readings.lean#L84)（标量、覆盖） · [`CommonRank.contact_eq`](../lean4_exit1/PermExit1/CommonRank.lean#L58)（标量、覆盖） · [`Readings.ordinary_ker`](../lean4_exit1/PermExit1/Readings.lean#L58)（标量、覆盖） · [`Readings.realize_read`](../lean4_exit1/PermExit1/Readings.lean#L23)（标量、覆盖） · [`Readings.multiplyLift_readings`](../lean4_exit1/PermExit1/Readings.lean#L118)（标量、覆盖）

## 引理 3　Strict two-step shadow

[英文原文 1045-1054](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1045) · [证明 1056-1072](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1056) · 本次核对为**分步推出**

**前提与范围**　0≤j，j+2≤n。满父项使 J_i 等于完整二次层，V 和 N 任意，只要求全部二次乘积包含在 N。

**推导**　pivot_count 按最小共字典序主元计维，pivot_shadow 让无交扩张成为主元，doubleShadow 双计数并用 connected 处理等号。strict_two_step_shadow 直接合并为任意两子空间的清分母不等式与等号充要条件，包括 n=2 和非前驱情形。

**原工程**　[`F3Shadow.doubleShadow`](../lean4_exit1/PermExit1/F3Shadow.lean#L77)（标量、覆盖） · [`F4Shadow.pivot_count`](../lean4_exit1/PermExit1/F4Shadow.lean#L27)（标量、覆盖） · [`F4Shadow.pivot_shadow`](../lean4_exit1/PermExit1/F4Shadow.lean#L71)（标量、覆盖） · [`F4Shadow.strictArrow`](../lean4_exit1/PermExit1/F4Shadow.lean#L104)（标量、覆盖） · [`F3Shadow.connected`](../lean4_exit1/PermExit1/F3Shadow.lean#L38)（标量、覆盖）

**补充证明**　[`SAInputs.strict_two_step_shadow`](SAInputs.lean#L59)（独立）

## 引理 4　A coarse alternative

[英文原文 1165-1176](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1165) · [证明 1178-1268](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1178) · 本次核对为**分步推出**

**前提与范围**　充分大 n，固定实际槽序列。Test2 即速率 49/100 的负指数矩检验，窗口为 |j−n/2|≤4n^(3/4)+10。尾界另对任意正整数 t、任意 z≥0 成立。独立抽样用同一成功率 x∈[0,1]。不放回抽样用 0≤h≤M、t≤M 和 x=h/M。

**推导**　Ground.columns、ColumnSystem.hit/miss、enumClosed/enumFree 和 rankWeight 做坐标归纳，enumMoment、modalBound 得 n⁻¹²。exponentialStep、smallerRate、failedMean 采用 49/200，无熵微分。failedWidth、failedFixed、restrictedWidth 分别给出全宽、210 log n 和各子集宽度。coarse_alternative 合并两支，含 42 log n 子集误差。twoPoint 把 [0,1] 上的 Hoeffding 引理应用于一个 Bernoulli 变量。英文给出中心化对数矩母函数的二阶导解释，Lean 调用 Mathlib 中该引理。独立分支按二项分布展开，binomial_mgf 将单次矩界取 t 次幂，independent_tail 在 ±4z/t 逐点支配闭尾事件。不放回分支由 urn_mgf、hypergeomStrong 处理正阈值，without_replacement_tail 在 z=0 用零参数矩界。两分支均允许 x=0,1。

**原工程**　[`SamplingLaw.coarseSuccess`](../lean4_exit1/PermExit1P2/SamplingLaw.lean#L60)（标量、覆盖） · [`SamplingLaw.part2_1`](../lean4_exit1/PermExit1P2/SamplingLaw.lean#L92)（标量、覆盖） · [`Thinning.failedWidth`](../lean4_exit1/PermExit1P2/Thinning.lean#L181)（标量、覆盖） · [`Thinning.failedFixed`](../lean4_exit1/PermExit1P2/Thinning.lean#L219)（标量、覆盖） · [`F3Contract.fixedAverage`](../lean4_exit1/PermExit1/F3Contract.lean#L95)（独立） · [`Enumerator.enumClosed`](../lean4_exit1/PermExit1P2/Enumerator.lean#L59)（标量、覆盖） · [`Enumerator.enumFree`](../lean4_exit1/PermExit1P2/Enumerator.lean#L82)（标量、覆盖） · [`RankWeight.rankWeight`](../lean4_exit1/PermExit1P2/RankWeight.lean#L13)（标量、覆盖） · [`RankWeight.enumMoment`](../lean4_exit1/PermExit1P2/RankWeight.lean#L62)（标量、覆盖） · [`Thinning.exponentialStep`](../lean4_exit1/PermExit1P2/Thinning.lean#L67)（标量、覆盖） · [`Thinning.smallerRate`](../lean4_exit1/PermExit1P2/Thinning.lean#L86)（标量、覆盖） · [`Thinning.failedMean`](../lean4_exit1/PermExit1P2/Thinning.lean#L161)（标量、覆盖） · [`RateBound.restrictedWidth`](../lean4_exit1/PermExit1P2/RateBound.lean#L71)（标量、覆盖） · [`Urn.urn_mgf`](../lean4_exit1/PermExit1P2/Urn.lean#L39)（标量、覆盖） · [`Urn.hypergeomStrong`](../lean4_exit1/PermExit1P2/Urn.lean#L108)（标量、覆盖） · [`Hoeffding.twoPoint`](../lean4_exit1/PermExit1P2/Hoeffding.lean#L20)（标量、覆盖） · [`Scales.binEvent`](../lean4_exit1/PermExit1P2/Scales.lean#L18)（标量、覆盖） · [`Urn.deviation`](../lean4_exit1/PermExit1P2/Urn.lean#L105)（标量、覆盖）

**补充证明**　[`SASampling.coarse_alternative`](SASampling.lean#L13)（独立） · [`LSampling.binomial_mgf`](LSampling.lean#L13)（独立） · [`LSampling.independent_tail`](LSampling.lean#L32)（独立） · [`LSampling.without_replacement_tail`](LSampling.lean#L64)（独立）

## 引理 5　Relative precision at a small band entrance

[英文原文 1274-1280](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1274) · [证明 1282-1331](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1282) · 本次核对为**分步推出**

**前提与范围**　两个入口按标签求和，即使相同也计两次。B<n^(-1/8)，a_sam=2^(-16001)，n 一致充分大，包含 B=0。

**推导**　fixedEncounter 的强形式是 (k/n)Pr_r(ν>0)≤δ_k，对 k+r≤n 有效。headEncounter、depDichotomy、firstAlternative 在 r=⌊n/4⌋ 给出固定样本全独立或 π(1/256)≤18B 的分支。thinningPower、bernHalf、sampledLoss、smallWidth、fixedFromHeads 合并成 relativePrecisionAtEntrance 的两个界及全子集宽度，零支没有把 Bernoulli 概率误判为零。

**原工程**　[`HeadSample.headEncounter`](../lean4_exit1/PermExit1P2/HeadSample.lean#L133)（标量、覆盖） · [`Variance.smallFixedLoss`](../lean4_exit1/PermExit1P2/Variance.lean#L128)（标量、覆盖） · [`RateBound.smallSampling`](../lean4_exit1/PermExit1P2/RateBound.lean#L120)（独立） · [`TreeBound.fixedFromHeads`](../lean4_exit1/PermExit1P2/TreeBound.lean#L81)（标量、覆盖） · [`Encounter.fixedEncounter`](../lean4_exit1/PermExit1P2/Encounter.lean#L70)（标量、覆盖） · [`HeadSample.depDichotomy`](../lean4_exit1/PermExit1P2/HeadSample.lean#L94)（标量、覆盖） · [`TreeBound.firstAlternative`](../lean4_exit1/PermExit1P2/TreeBound.lean#L63)（标量、覆盖） · [`Thinning.thinningPower`](../lean4_exit1/PermExit1P2/Thinning.lean#L135)（标量、覆盖） · [`Variance.bernHalf`](../lean4_exit1/PermExit1P2/Variance.lean#L30)（标量、覆盖） · [`RateBound.smallWidth`](../lean4_exit1/PermExit1P2/RateBound.lean#L103)（标量、覆盖）

**补充证明**　[`PHeadBound.relativePrecisionAtEntrance`](PHeadBound.lean#L63)（独立）

## 引理 6　Fixed rates below one half

[英文原文 1336-1343](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1336) · [证明 1345-1367](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1345) · 本次核对为**分步推出**

**前提与范围**　0<x<1/2 固定，k/n→1/2，槽损失一致趋零。允许域、父项、层数与强制集合随 n 变，只固定 |Q| 上界，无小 B 前提。

**推导**　fixedRateEncounter 用 fixedEncounter 和 binGap，fixedRateMean 用较大速率 y 上的零缺陷事件及 smallerRate，fixedRateForced 按真实 x 的条件概率计费。fixedRatesUniform 给统一消失上界，fixedRatesBelowOneHalf 给任意序列极限。随后的例子采用实际负和列，slot_powers 与 circuit_example 消去抽象 Powers 假设，保留 B=0 和 x^n。

**原工程**　[`SamplePlan.sampleUniform`](../lean4_exit1/PermExit1P2/SamplePlan.lean#L16)（标量、覆盖） · [`RateBound.fixedBelow`](../lean4_exit1/PermExit1P2/RateBound.lean#L13)（标量、覆盖） · [`RateBound.fixedAndForced`](../lean4_exit1/PermExit1P2/RateBound.lean#L54)（标量、覆盖） · [`SamplingLaw.part2_1`](../lean4_exit1/PermExit1P2/SamplingLaw.lean#L92)（标量、覆盖） · [`Encounter.fixedEncounter`](../lean4_exit1/PermExit1P2/Encounter.lean#L70)（标量、覆盖） · [`SampleTail.binGap`](../lean4_exit1/PermExit1P2/SampleTail.lean#L39)（标量、覆盖） · [`Thinning.smallerRate`](../lean4_exit1/PermExit1P2/Thinning.lean#L86)（标量、覆盖）

**补充证明**　[`PRates.fixedRatesBelowOneHalf`](PRates.lean#L137)（独立） · [`PRates.fixedRatesUniform`](PRates.lean#L100)（独立） · [`SASampling.slot_powers`](SASampling.lean#L39)（独立） · [`SASampling.circuit_example`](SASampling.lean#L69)（独立） · [`PRates.fixedRateEncounter`](PRates.lean#L28)（独立） · [`PRates.fixedRateMean`](PRates.lean#L54)（独立） · [`PRates.fixedRateForced`](PRates.lean#L87)（独立）

## 引理 7　Adjacent multiplication

[英文原文 1390-1395](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1390) · [证明 1397-1489](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1397) · 本次核对为**已核对**

**前提与范围**　任意 m′ 个槽，0≤s<m′，任意 V≤B₁ 与 Y≤B_s，特征零。下侧令 q=m′−2s，其他情形取 q=2s+2−m′。

**推导**　simultaneous 同时达到每个 q 行子阵的秩。adjSize、evaluatedRows、downLower、downInvert、vanishedPoint、interpolation 给方阵及非奇异性，primeMinor、differentMinor、adj_mod_kernel、detPower、adj_factor 给 Catalan 重数。transverse 与 originBound 导出 adj_defect，actionBound 约束像，neighbor 用互补顶配对反射。清分母作用于可逆行变换 U（Lean 中记为 V），其提升 B 的行列式与素因子互素。零行出现在模该因子的 BA 中。

**原工程**　[`F3Factor.adj_factor`](../lean4_exit1/PermExit1/F3Factor.lean#L105)（标量、覆盖） · [`F3Defect.adj_defect`](../lean4_exit1/PermExit1/F3Defect.lean#L61)（标量、覆盖） · [`F3Action.neighbor`](../lean4_exit1/PermExit1/F3Action.lean#L176)（标量、覆盖） · [`GNeighbor.neighbor`](../lean4_exit1/PermExit1P2/GNeighbor.lean#L43)（标量、覆盖） · [`F3Adj.adjSize`](../lean4_exit1/PermExit1/F3Adj.lean#L24)（标量、覆盖） · [`F3Down.evaluatedRows`](../lean4_exit1/PermExit1/F3Down.lean#L161)（标量、覆盖） · [`F3Down.downLower`](../lean4_exit1/PermExit1/F3Down.lean#L16)（标量、覆盖） · [`F3Down.downInvert`](../lean4_exit1/PermExit1/F3Down.lean#L44)（标量、覆盖） · [`F3Down.vanishedPoint`](../lean4_exit1/PermExit1/F3Down.lean#L221)（标量、覆盖） · [`F3Generic.interpolation`](../lean4_exit1/PermExit1/F3Generic.lean#L45)（标量、覆盖） · [`F3Prime.primeMinor`](../lean4_exit1/PermExit1/F3Prime.lean#L141)（标量、覆盖） · [`F3Factor.differentMinor`](../lean4_exit1/PermExit1/F3Factor.lean#L13)（标量、覆盖） · [`F3Prime.adj_mod_kernel`](../lean4_exit1/PermExit1/F3Prime.lean#L198)（标量、覆盖） · [`F3Div.detPower`](../lean4_exit1/PermExit1/F3Div.lean#L19)（标量、覆盖） · [`F3Transverse.transverse`](../lean4_exit1/PermExit1/F3Transverse.lean#L128)（标量、覆盖） · [`F3Defect.originBound`](../lean4_exit1/PermExit1/F3Defect.lean#L32)（标量、覆盖） · [`F3Action.actionBound`](../lean4_exit1/PermExit1/F3Action.lean#L85)（标量、覆盖） · [`F3Adj.simultaneous`](../lean4_exit1/PermExit1/F3Adj.lean#L139)（标量、覆盖）

## 引理 8　A simultaneous filtration

[英文原文 1491-1517](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1491) · [证明 1519-1549](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1519) · 本次核对为**分步推出**

**前提与范围**　s 在扩展窗口，固定整数 b≥3，R 含至多 3n^(19/20) 个已读槽，底层应答概率 u/m′，c∈{1/32,a_sam}。

**推导**　Cursor.weighted 归一正负子空间，supportPiece、multiplyPiece、CommonSlices.adjacent 跟踪同一路径。Ground.slotRanks、Ground.slices 给真实限制秩，repin 对 0<q、q+1≤M_s 证明再固定一个槽的亏损与零槽比例，totalOrder 给固定深度的均匀平均。逐节点可取 C(c)=32/c²，固定深度与均匀读集只用于平均断言。父层用 q=1+|m′−2u′−1|。在 |u′−m′/2|≤cn/8 内，充分大 n 给 q+2≤M_s。pinned_sizes 同时处理缺席和出席分支，子层 q′≤q+1。pinned_mean 以子层的 q′ 调用 repin，得到 m′U(R)/(M_s(M_s−1))。

**原工程**　[`Branch.Cursor.weighted`](../lean4_exit1/PermExit1P2/Branch.lean#L47)（标量、覆盖） · [`Slices.multiplyPiece`](../lean4_exit1/PermExit1P2/Slices.lean#L71)（标量、覆盖） · [`Slices.CommonSlices.adjacent`](../lean4_exit1/PermExit1P2/Slices.lean#L131)（标量、覆盖） · [`Repin.repin`](../lean4_exit1/PermExit1P2/Repin.lean#L117)（标量、覆盖） · [`GNeighbor.slices`](../lean4_exit1/PermExit1P2/GNeighbor.lean#L58)（标量、覆盖） · [`Slices.supportPiece`](../lean4_exit1/PermExit1P2/Slices.lean#L43)（标量、覆盖） · [`GNeighborRank.slotRanks`](../lean4_exit1/PermExit1P2/GNeighborRank.lean#L77)（标量、覆盖） · [`OrderLaw.totalOrder`](../lean4_exit1/PermExit1P2/OrderLaw.lean#L114)（标量、覆盖） · [`Scales.adjacentSize`](../lean4_exit1/PermExit1P2/Scales.lean#L56)（标量、覆盖）

**补充证明**　[`LSampling.pinned_sizes`](LSampling.lean#L75)（独立） · [`LSampling.pinned_mean`](LSampling.lean#L82)（独立）

## 引理 9　Signed potential

[英文原文 1557-1576](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1557) · [证明 1578-1618](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1578) · 本次核对为**吻合**

**前提与范围**　沿引理 8 的任意节点，i 未读，k 异于 i 且未读。各步上下权重至少 1/3，m′≥n/2，零槽单独加 1。

**推导**　ReadBand.step/segment/basic 证明非负移位与系数 3、8，二者相加即 11。readIdentity、readDrift、nodeCosts 在底层应答律下给精确漂移，C(b)=22b 足够。projectionFormula、physicalPotential、skippedPotential 给其他槽的条件势不等式。

**原工程**　[`Signed.ReadBand.basic`](../lean4_exit1/PermExit1P2/Signed.lean#L65)（标量、覆盖） · [`Signed.ReadBand.expected`](../lean4_exit1/PermExit1P2/Signed.lean#L79)（标量、覆盖） · [`Mixing.skippedPotential`](../lean4_exit1/PermExit1P2/Mixing.lean#L111)（标量、覆盖） · [`NodeCosts.nodeCosts`](../lean4_exit1/PermExit1P2/NodeCosts.lean#L82)（标量、覆盖） · [`Signed.segment`](../lean4_exit1/PermExit1P2/Signed.lean#L38)（标量、覆盖） · [`Drift.readIdentity`](../lean4_exit1/PermExit1P2/Drift.lean#L44)（标量、覆盖） · [`Drift.readDrift`](../lean4_exit1/PermExit1P2/Drift.lean#L50)（标量、覆盖） · [`NodeCosts.projectionFormula`](../lean4_exit1/PermExit1P2/NodeCosts.lean#L41)（标量、覆盖） · [`Geometry.physicalPotential`](../lean4_exit1/PermExit1P2/Geometry.lean#L151)（标量、覆盖）

## 引理 10　Repeated use of a single direction

[英文原文 1630-1642](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1630) · [证明 1644-1722](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1644) · 本次核对为**分步推出**

**前提与范围**　固定整数 L≥1、b≥max(3,L+1)，同一节点和同一个可用方向，含零槽与 c′=0。

**推导**　repeatedLift 与 sameDirPow10 用特征零保证可除以 a+1，给出 T_j 包含、代表等式与秩界。directionRank、chooseNormalize 两次扣相邻损失，DirectionData.one、telescoped、reverse 给出 15、19、1+3/L 和 60。mixFormulas、pureGrowth、nodeCosts 联合控制上下混合，总系数 80 足够。γ_L 定义为非负超额，允许所有比值均低于 1。

**原工程**　[`F3Direction.sameDirPow10`](../lean4_exit1/PermExit1/F3Direction.lean#L126)（标量、覆盖） · [`Mixing.DirectionData.telescoped`](../lean4_exit1/PermExit1P2/Mixing.lean#L58)（标量、覆盖） · [`Mixing.DirectionData.reverse`](../lean4_exit1/PermExit1P2/Mixing.lean#L79)（标量、覆盖） · [`NodeCosts.nodeCosts`](../lean4_exit1/PermExit1P2/NodeCosts.lean#L82)（标量、覆盖） · [`F3Direction.repeatedLift`](../lean4_exit1/PermExit1/F3Direction.lean#L107)（标量、覆盖） · [`DirectionRank.directionRank`](../lean4_exit1/PermExit1P2/DirectionRank.lean#L70)（标量、覆盖） · [`DirectionRank.chooseNormalize`](../lean4_exit1/PermExit1P2/DirectionRank.lean#L10)（标量、覆盖） · [`NodeCosts.mixFormulas`](../lean4_exit1/PermExit1P2/NodeCosts.lean#L16)（标量、覆盖） · [`SameDirection.pureGrowth`](../lean4_exit1/PermExit1P2/SameDirection.lean#L125)（标量、覆盖）

## 引理 11　A common prefix

[英文原文 1727-1750](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1727) · [证明 1752-1776](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1752) · 本次核对为**分步推出**

**前提与范围**　引理 8 的任意初始子空间，固定 b、c，均匀不放回选槽与底层应答。整数深度从 ⌈n^(19/20)⌉ 到 ⌈2n^(19/20)⌉−1。

**推导**　prices、driftStep、estimates 控制到 horizon（含端点），commonPrefix 的 Law 第一项显式写较短的严格区间。按 depthChoice 先固定深度，再由 fourAtOnce 选一个次序并 extendOrder，四项倍数为 4、24、8、16。移位 (2b+5)32/c²，零分母单独处理。

**原工程**　[`CommonPrefix.commonPrefix`](../lean4_exit1/PermExit1P2/CommonPrefix.lean#L42)（标量、覆盖） · [`CommonPrefix.prefixApply`](../lean4_exit1/PermExit1P2/CommonPrefix.lean#L59)（独立） · [`PrefixDrift.estimates`](../lean4_exit1/PermExit1P2/PrefixDrift.lean#L67)（标量、覆盖） · [`PrefixFour.fourAtOnce`](../lean4_exit1/PermExit1P2/PrefixFour.lean#L68)（标量、覆盖） · [`GNeighbor.slices`](../lean4_exit1/PermExit1P2/GNeighbor.lean#L58)（标量、覆盖） · [`PrefixDrift.driftStep`](../lean4_exit1/PermExit1P2/PrefixDrift.lean#L46)（标量、覆盖） · [`OrderSlices.horizon`](../lean4_exit1/PermExit1P2/OrderSlices.lean#L66)（标量、覆盖） · [`PrefixDepth.depthChoice`](../lean4_exit1/PermExit1P2/PrefixDepth.lean#L40)（标量、覆盖）

## 引理 12　Nested sets

[英文原文 1788-1792](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1788) · [证明 1794-1821](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1794) · 本次核对为**分步推出**

**前提与范围**　S⊆T⊆[n]，保留 T 内与 S 相交的所有无序二元子集，允许 S=∅ 或 S=T，特征零。

**推导**　leadCard、pairBoundCount 计嵌套两套首项。mainDiagonal 和 offDiagonal 用加性格权和矩形两种方向建立两组三角读数，colorRank 分组计秩，fullCost 扣去至多 |S| 个平方。nestedQuad12 与 nestedSimple 分别给精确式与四分之一式。

**原工程**　[`F3Nested.nestedQuad12`](../lean4_exit1/PermExit1/F3Nested.lean#L60)（标量、覆盖） · [`F3Touch.nestedSimple`](../lean4_exit1/PermExit1/F3Touch.lean#L98)（独立） · [`F3Leading.leadCard`](../lean4_exit1/PermExit1/F3Leading.lean#L79)（标量、覆盖） · [`F3Leading.pairBoundCount`](../lean4_exit1/PermExit1/F3Leading.lean#L118)（标量、覆盖） · [`F3RectangleTest.mainDiagonal`](../lean4_exit1/PermExit1/F3RectangleTest.lean#L92)（标量、覆盖） · [`F3RectangleTest.offDiagonal`](../lean4_exit1/PermExit1/F3RectangleTest.lean#L72)（标量、覆盖） · [`F3Nested.colorRank`](../lean4_exit1/PermExit1/F3Nested.lean#L26)（标量、覆盖）

## 引理 13　Concentration on a cross

[英文原文 1830-1836](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1830) · [证明 1838-1881](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1838) · 本次核对为**分步推出**

**前提与范围**　特征零，n≥2。在 Φ₁ 的普通对称代数中取任意一行 U 和一列 C，H=U+C。一般维数界没有大交叉维数前提。

**推导**　row_square 与 row_mem 把同轴和矩形关系放进 J₀。对 H 取商后用最大秩线性束选择子空间。on_cross 给出五次吸收。cross_bounds 按两轴的维数大小选取 oriented 的方向，以子空间的维数公式比较较大轴和 H，得 dim U₁+w≥max(dim U,dim C)+dim H≥3 dim H/2。同一个 U₁ 在 dim H≥999w/1000 或 ≥7w/8 时分别有维数下界 997w/2000 或 5w/16。concentration_on_a_cross 仅是第一个专门情形。

**原工程**　[`F3Cross.crossSpace`](../lean4_exit1/PermExit1/F3Cross.lean#L119)（标量、覆盖） · [`F3Rows.onCross`](../lean4_exit1/PermExit1/F3Rows.lean#L141)（标量、覆盖） · [`F3PowerDim.concentrated`](../lean4_exit1/PermExit1/F3PowerDim.lean#L127)（标量、覆盖） · [`F3LargeCross.wideCross`](../lean4_exit1/PermExit1/F3LargeCross.lean#L98)（标量、覆盖） · [`F3Pencil.pencilRange`](../lean4_exit1/PermExit1/F3Pencil.lean#L15)（标量、覆盖） · [`F3Pencil.bestRow`](../lean4_exit1/PermExit1/F3Pencil.lean#L62)（标量、覆盖）

**补充证明**　[`PCrossAlgebra.on_cross`](PCrossAlgebra.lean#L121)（独立） · [`PCross.concentration_on_a_cross`](PCross.lean#L174)（独立） · [`PCross.oriented`](PCross.lean#L115)（独立） · [`LDiagonal.cross_bounds`](LDiagonal.lean#L57)（独立）

## 引理 14　Absorbing an arbitrary cell

[英文原文 1886-1890](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1886) · [证明 1892-1922](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1892) · 本次核对为**分步推出**

**前提与范围**　特征零，x 为任意特化后的实际格，三阶子式取三行三列。五次式覆盖两种朝向且允许指标重合。

**推导**　F3.detAbsorbs 展开九个二阶子式乘积得两倍目标，消去 2。fifthForm、fifthAbsorbs 把主项拆成同轴乘积乘两个矩形差，余项按两行成对分组。detInSpace、fifthInSpace 再作实际像。

**原工程**　[`F3AbsorbIdentities.detAbsorbs`](../lean4_exit1/PermExit1/F3AbsorbIdentities.lean#L23)（标量、覆盖） · [`F3AbsorbIdentities.fifthAbsorbs`](../lean4_exit1/PermExit1/F3AbsorbIdentities.lean#L56)（标量、覆盖） · [`F3AbsorbIdentities.detInSpace`](../lean4_exit1/PermExit1/F3AbsorbIdentities.lean#L80)（标量、覆盖） · [`F3AbsorbIdentities.fifthInSpace`](../lean4_exit1/PermExit1/F3AbsorbIdentities.lean#L89)（标量、覆盖） · [`F3AbsorbIdentities.fifthForm`](../lean4_exit1/PermExit1/F3AbsorbIdentities.lean#L48)（标量、覆盖）

## 引理 15　Odd multipliers

[英文原文 1924-1932](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1924) · [证明 1934-1987](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1934) · 本次核对为**分步推出**

**前提与范围**　n 充分大，w≥n/16，特征零且阈值与域无关。d_Z∈{3,5}，先取 Z，再任取整数 b≥3、k_J≥0，零次幂含单位。

**推导**　F3.denseAbsorber 用 wideCross 的 7/8 阈值，余下由 heavyBound、matchBound 在 r=⌊w/512⌋ 下选元组。countFootprints、sourceRead 先在带重复因子读数上三角检验，sourceLoss 再扣除重复槽损失。absorb13_15、absorptionPowers 得统一维数常数及 2q_J=D_*+b。

**原工程**　[`F3Odd.absorb13_15`](../lean4_exit1/PermExit1/F3Odd.lean#L57)（标量、覆盖） · [`GOdd.odd`](../lean4_exit1/PermExit1P2/GOdd.lean#L29)（标量、覆盖） · [`F3Odd.denseAbsorber`](../lean4_exit1/PermExit1/F3Odd.lean#L33)（标量、覆盖） · [`F3LargeCross.wideCross`](../lean4_exit1/PermExit1/F3LargeCross.lean#L98)（标量、覆盖） · [`F3Counts.heavyBound`](../lean4_exit1/PermExit1/F3Counts.lean#L142)（标量、覆盖） · [`F3Matching.matchBound`](../lean4_exit1/PermExit1/F3Matching.lean#L57)（标量、覆盖） · [`F3Footprints.countFootprints`](../lean4_exit1/PermExit1/F3Footprints.lean#L45)（标量、覆盖） · [`F3SourceRead.sourceRead`](../lean4_exit1/PermExit1/F3SourceRead.lean#L31)（标量、覆盖） · [`F3SourceRead.sourceLoss`](../lean4_exit1/PermExit1/F3SourceRead.lean#L34)（标量、覆盖） · [`F3Absorption.absorptionPowers`](../lean4_exit1/PermExit1/F3Absorption.lean#L77)（标量、覆盖）

## 例 4　Why deletion must precede projection

[英文原文 1989-2000](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L1989) · 本次核对为**吻合**

**前提与范围**　四个槽为两条异行、异列的矩形对角线，按 12、13、14、23、24、34 读数。

**推导**　Rectangle.physical_image、mem_iff 把实际 J 刻画成 (t,a,b,c,d,−t)。restrict_first 令 t=a=b=0 后删除第二槽全零，project_first 取 (1,0,0,0,0,−1) 反向操作留下 −e₃e₄ 且无避开第一槽的提升。deletion 汇合两个结论。

**补充证明**　[`PRectangle.physical_image`](PRectangle.lean#L131)（独立） · [`PRectangle.mem_iff`](PRectangle.lean#L144)（独立） · [`PRectangle.deletion`](PRectangle.lean#L153)（独立） · [`PExamples.restrict_first`](PExamples.lean#L21)（独立） · [`PExamples.project_first`](PExamples.lean#L31)（独立）

## 引理 16　Restriction before projection

[英文原文 2002-2014](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2002) · [证明 2016-2038](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2016) · 本次核对为**分步推出**

**前提与范围**　n 足够大，粗判据失败，c 和 M_s 如共同过滤引理，w₀=O(log n)，任取满足共同前缀界的 R。δ>0 固定，内部秩指投影到 T 内全部二元坐标的秩。

**推导**　trimLoss 给删除损失。lowerLinear、cutCols、fraction、selectLinear 用抽样交数、纯删除和极大化，给 |H_Φ|≤8U(R)/c 及剩余线性形式秩 ≥c|S|/8。Ready.wide、odd、quad 保持奇次和二次供给，highDegree14 的小损失分支另用 w₀≤1/n。pathLift、allParts 对每个回答提升，Quad.mass、tauSum 和 chooseStepReal 给分层、混合及单步权重。

**原工程**　[`TallLinear.selectLinear`](../lean4_exit1/PermExit1P2/TallLinear.lean#L104)（标量、覆盖） · [`TallReady.Ready.odd`](../lean4_exit1/PermExit1P2/TallReady.lean#L52)（标量、覆盖） · [`TallReady.Ready.quad`](../lean4_exit1/PermExit1P2/TallReady.lean#L67)（标量、覆盖） · [`TallTrim.trimLoss`](../lean4_exit1/PermExit1P2/TallTrim.lean#L50)（标量、覆盖） · [`TallLift.pathLift`](../lean4_exit1/PermExit1P2/TallLift.lean#L100)（标量、覆盖） · [`HighDegree.highDegree14`](../lean4_exit1/PermExit1P2/HighDegree.lean#L63)（标量、覆盖） · [`TallLinear.lowerLinear`](../lean4_exit1/PermExit1P2/TallLinear.lean#L39)（标量、覆盖） · [`TallLinear.cutCols`](../lean4_exit1/PermExit1P2/TallLinear.lean#L71)（标量、覆盖） · [`TallLift.allParts`](../lean4_exit1/PermExit1P2/TallLift.lean#L114)（标量、覆盖） · [`QuadMass.tauSum`](../lean4_exit1/PermExit1P2/QuadMass.lean#L28)（标量、覆盖） · [`OpenForce.chooseStepReal`](../lean4_exit1/PermExit1P2/OpenForce.lean#L16)（标量、覆盖）

## 引理 17　Interior of the degree polytope

[英文原文 2087-2095](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2087) · [证明 2101-2165](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2101) · 本次核对为**分步推出**

**前提与范围**　b≥3 固定，Z′、J′、Φ′₁ 先删后投影。先取 L_cut 使 1/L_cut<min(η_Z/8,c²/4096)，再取整数 k_J>2((b+1)d_Z+1)L_cut+2。全维内点在剩余 N 个坐标的实空间内。

**推导**　Tall.key、headRank、headIndep 用同一方向的权重及字典序，single、grow 按线性形式、奇次、二次顺序延长，最多损失 D!。Ready.interior 固定正权主元集合，重端用 tailCompare 有限求和，中段用严格 >1 的计数。interiorByWeight 处理负总和及归一化，FiniteSeparation.strictInterior 用紧性和分离。

**原工程**　[`TallOrder.headIndep`](../lean4_exit1/PermExit1P2/TallOrder.lean#L88)（标量、覆盖） · [`TallHull.interiorByWeight`](../lean4_exit1/PermExit1P2/TallHull.lean#L57)（标量、覆盖） · [`TallInterior.Ready.interior`](../lean4_exit1/PermExit1P2/TallInterior.lean#L54)（标量、覆盖） · [`HighDegree.highDegree14`](../lean4_exit1/PermExit1P2/HighDegree.lean#L63)（标量、覆盖） · [`TallOrder.headRank`](../lean4_exit1/PermExit1P2/TallOrder.lean#L62)（标量、覆盖） · [`QuadLevels.tailCompare`](../lean4_exit1/PermExit1P2/QuadLevels.lean#L15)（标量、覆盖）

## 引理 18　Change of field and equal stars

[英文原文 2167-2177](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2167) · [证明 2179-2247](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2179) · 本次核对为**分步推出**

**前提与范围**　任意特征零域，1≤D≤N，γ>0，目标向量在次数向量凸包全维内部。对每个输入 V 同时搬运乘子和输入，缩放共用。

**推导**　Bridge.embedFinite、rankTransport 与 Transport.descendBoth、toComplex 共用有限系数域，保乘积秩、列独立和 τ。RowBasis.lower、minimum 以实正行列式乘指数取极小。changeGram、detSlope、equalAtMin 得各星和，designResolvent 给正压缩及谱。part1_1 在空输入取缩放，Physical.equal_stars 再联合 sameProductRanks 和 scaledTau 覆盖任意输入层。

**原工程**　[`Bridge.rankTransport`](../lean4_exit1/PermExit1/Bridge.lean#L54)（独立） · [`BridgeScale.scaledTau`](../lean4_exit1/PermExit1/BridgeScale.lean#L107)（独立） · [`BridgeScale.scaleProduct`](../lean4_exit1/PermExit1/BridgeScale.lean#L133)（独立） · [`EqualStars.part1_1`](../lean4_exit1/PermExit1P1/EqualStars.lean#L52)（标量、覆盖） · [`BridgeField.embedFinite`](../lean4_exit1/PermExit1/BridgeField.lean#L96)（标量、覆盖） · [`DModel.descendBoth`](../lean4_exit1/PermExit1P2/DModel.lean#L62)（标量、覆盖） · [`DModel.toComplex`](../lean4_exit1/PermExit1P2/DModel.lean#L80)（标量、覆盖） · [`Minimum.minimum`](../lean4_exit1/PermExit1P1/Minimum.lean#L32)（标量、覆盖） · [`Stars.changeGram`](../lean4_exit1/PermExit1P1/Stars.lean#L67)（标量、覆盖） · [`Stars.detSlope`](../lean4_exit1/PermExit1P1/Stars.lean#L14)（标量、覆盖） · [`Stars.equalAtMin`](../lean4_exit1/PermExit1P1/Stars.lean#L80)（标量、覆盖） · [`Scaling.designResolvent`](../lean4_exit1/PermExit1P1/Scaling.lean#L85)（标量、覆盖） · [`Scaling.sameProductRanks`](../lean4_exit1/PermExit1P1/Scaling.lean#L59)（标量、覆盖）

**补充证明**　[`PStars.equal_stars`](PStars.lean#L25)（独立）

## 引理 19　Quadratic exception set

[英文原文 2253-2258](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2253) · [证明 2260-2303](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2260) · 本次核对为**分步推出**

**前提与范围**　任意固定实数 0<c≤1，所有槽子集 S 满足 w(S)≥c|S|。任意 t(n)=o(n)，充分大 n 后统一于域、来源和 |R|≤t(n) 的纯删除。

**推导**　Quad.VariableRate.chooseRate、retainedRanks 先固定 c₃、截点和 γ，再在删除后最大化，留 N≥n/2 及入射和内部秩。pick、heavyCounts、tailCompare、middleWeight 对比严格上层秩，interiorOfRanks 证明全维内点。Physical.quadratic_exception、quadratic_sublinear 重新编号并调用 equal_stars。单独取截点 8/c₃+1，实际查询树取 9/c₃，两者都严格大于 8/c₃。一般 c 的 retainedRanks 在 PQuad，库中 QuadFit 的同名声明对应固定速率。

**原工程**　[`F3Touch.quadException19`](../lean4_exit1/PermExit1/F3Touch.lean#L126)（独立） · [`QuadFit.retainedRanks`](../lean4_exit1/PermExit1P2/QuadFit.lean#L35)（标量、覆盖） · [`QuadInterior.interiorOfRanks`](../lean4_exit1/PermExit1P2/QuadInterior.lean#L16)（标量、覆盖） · [`EqualStars.part1_1`](../lean4_exit1/PermExit1P1/EqualStars.lean#L52)（标量、覆盖） · [`EndPlan.endUniform`](../lean4_exit1/PermExit1P2/EndPlan.lean#L40)（标量、覆盖） · [`QuadLevels.tailCompare`](../lean4_exit1/PermExit1P2/QuadLevels.lean#L15)（标量、覆盖）

**补充证明**　[`PQuad.interiorOfRanks`](PQuad.lean#L247)（独立） · [`PStars.quadratic_exception`](PStars.lean#L46)（独立） · [`PStars.quadratic_sublinear`](PStars.lean#L66)（独立） · [`PQuad.chooseRate`](PQuad.lean#L26)（独立） · [`PStars.equal_stars`](PStars.lean#L25)（独立） · [`PQuad.retainedRanks`](PQuad.lean#L74)（独立） · [`PQuad.heavyCounts`](PQuad.lean#L150)（独立） · [`PQuad.middleWeight`](PQuad.lean#L191)（独立） · [`PQuad.strictWeight`](PQuad.lean#L223)（独立）

## 命题 1　Relative trace estimate

[英文原文 2328-2337](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2328) · [证明 2819-2825](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2819) · 本次核对为**已核对**

**前提与范围**　c_Q、C_win、C_mom 正，D≥1 固定，n 充分大，N∈[n/2,2n]，j+D≤N，偏差≤C_win n^(3/4)，实数 l∈[log n,C_mom√n log n]。SpectralData 为 Q=uu*≤I、等星和、迹≥c_Q N^D，并要求 ran Q≤W。

**推导**　spectralInput 由正平方根和列重编号写成 Q=uu*。n 充分大使 log n>4。productSpace 是真实乘积张成，meanMix 是两投影秩和减原秩再除 N·C(N,j)，relativeError 与 twoScales 给式 (13) 两项最小值。整数 part1_4 之外，Paper1.trace_product_real 由 centralBand、windowOrder、uniformAnalyticCost 与 windowTransfer 取得真实交换行上的投影界和乘积维数界。

**原工程**　[`TraceBounds.part1_4`](../lean4_exit1/PermExit1P1/TraceBounds.lean#L69)（标量、覆盖） · [`TraceBounds.traceWindowReal`](../lean4_exit1/PermExit1P1/TraceBounds.lean#L18)（标量、覆盖） · [`Window.windowTransfer`](../lean4_exit1/PermExit1P1/Window.lean#L16)（标量、覆盖） · [`UniformPrice.uniformAnalyticCost`](../lean4_exit1/PermExit1P1/UniformPrice.lean#L54)（标量、覆盖） · [`Interface.spectralInput`](../lean4_exit1/PermExit1P1/Interface.lean#L16)（标量、覆盖） · [`Transfer.productSpace`](../lean4_exit1/PermExit1P1/Transfer.lean#L27)（标量、覆盖） · [`Mixing.meanMix`](../lean4_exit1/PermExit1P1/Mixing.lean#L74)（标量、覆盖） · [`Price.relativeError`](../lean4_exit1/PermExit1P1/Price.lean#L19)（标量、覆盖） · [`ExchangeMatrix.twoScales`](../lean4_exit1/PermExit1P1/ExchangeMatrix.lean#L41)（标量、覆盖） · [`Band.centralBand`](../lean4_exit1/PermExit1P1/Band.lean#L18)（标量、覆盖） · [`UniformPrice.windowOrder`](../lean4_exit1/PermExit1P1/UniformPrice.lean#L21)（标量、覆盖）

**补充证明**　[`SBTrace.trace_product_real`](SBTrace.lean#L12)（独立）

## 引理 20　Positive representation

[英文原文 2348-2377](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2348) · [证明 2379-2403](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2379) · 本次核对为**分步推出**

**前提与范围**　N>0，q′∈{j,j+D}，θ=q′/N，三独立等概率符号。jensenTrace 实际适用于任意复符号、l≥2。

**推导**　site 与 recover 的虚部符号和生成、湮灭方向吻合。Paper1.site_quarter 给 I/4 界，siteRecovery、recoverDistinct、frameMean 逐点恢复，frameTrace 用众数层。利用 kadison 的正平方及 jensenTrace 的 A* A 本征基，直接得到无损复矩阵界。

**原工程**　[`LocalSign.sitePositive`](../lean4_exit1/PermExit1P1/LocalSign.lean#L30)（标量、覆盖） · [`LocalSign.siteRecovery`](../lean4_exit1/PermExit1P1/LocalSign.lean#L62)（标量、覆盖） · [`Frame.frameMean`](../lean4_exit1/PermExit1P1/Frame.lean#L41)（标量、覆盖） · [`Frame.frameTrace`](../lean4_exit1/PermExit1P1/Frame.lean#L80)（标量、覆盖） · [`Frame.recoverDistinct`](../lean4_exit1/PermExit1P1/Frame.lean#L28)（标量、覆盖） · [`Jensen.jensenTrace`](../lean4_exit1/PermExit1P1/Jensen.lean#L44)（标量、覆盖） · [`Jensen.kadison`](../lean4_exit1/PermExit1P1/Jensen.lean#L16)（标量、覆盖）

**补充证明**　[`PExamples.site_quarter`](PExamples.lean#L49)（独立）

## 引理 21　Two normalizations

[英文原文 2409-2429](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2409) · [证明 2431-2481](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2431) · 本次核对为**已核对**

**前提与范围**　两层中心分别为 j/N 和 (j+D)/N，分母 c₊、c₋ 固定。算子估计用 N≤3j、3(j+D)≤2N、u+v′≤D 和谱数据的等星和、迹下界。

**推导**　balance、expandT、expandU 和 twoCenters 区分层迹与常数词，centeredStars 消去 (0,1)。both_normalizations 对 Q 和 Qᵀ 各用一次 scaleSandwich。库内 evenGain 使用输入中心。even_at_layer 以 q′=j 或 j+D 代入 factorApprox 比较两种前因子，分别乘 yˢ 和 xˢ 后相减，用 centerPower 估计 xˢ−yˢ，再由 y≥1/3 消去 yˢ。even_both 由 δ(N,q′)≤(D+1)δ(N,j) 得到同一尺度的偶数项估计。output_four 对 (8,2,2,4) 直接算出 1、7/6 和 −1/6。该例 8>3×2，只验证精确公式。

**原工程**　[`Operators.balance`](../lean4_exit1/PermExit1P1/Operators.lean#L68)（标量、覆盖） · [`Operators.expandT`](../lean4_exit1/PermExit1P1/Operators.lean#L78)（标量、覆盖） · [`Operators.expandU`](../lean4_exit1/PermExit1P1/Operators.lean#L93)（标量、覆盖） · [`Centering.centeredStars`](../lean4_exit1/PermExit1P1/Centering.lean#L109)（标量、覆盖） · [`EvenGain.evenGain`](../lean4_exit1/PermExit1P1/EvenGain.lean#L37)（标量、覆盖） · [`LayerTrace.traceT`](../lean4_exit1/PermExit1P1/LayerTrace.lean#L94)（标量、覆盖） · [`LayerTrace.traceU`](../lean4_exit1/PermExit1P1/LayerTrace.lean#L107)（标量、覆盖） · [`Interface.spectralInput`](../lean4_exit1/PermExit1P1/Interface.lean#L16)（标量、覆盖） · [`Centering.twoCenters`](../lean4_exit1/PermExit1P1/Centering.lean#L124)（标量、覆盖） · [`Sandwich.scaleSandwich`](../lean4_exit1/PermExit1P1/Sandwich.lean#L32)（标量、覆盖） · [`Expansion.xCoef`](../lean4_exit1/PermExit1P1/Expansion.lean#L70)（标量、覆盖） · [`FactorScale.factorApprox`](../lean4_exit1/PermExit1P1/FactorScale.lean#L58)（标量、覆盖） · [`FactorScale.centerPower`](../lean4_exit1/PermExit1P1/FactorScale.lean#L26)（标量、覆盖）

**补充证明**　[`SBTrace.both_normalizations`](SBTrace.lean#L31)（独立） · [`RProduct.output_four`](RProduct.lean#L149)（独立） · [`LCenter.even_at_layer`](LCenter.lean#L10)（独立） · [`LCenter.even_both`](LCenter.lean#L61)（独立）

## 引理 22　A conditional moment bound

[英文原文 2483-2487](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2483) · [证明 2495-2546](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2495) · 本次核对为**分步推出**

**前提与范围**　0<u+v′≤D，Q 收缩，N>0、N≤2n、4<l、log n≤l，各层按本层密度居中。

**推导**　用 signMoment 的 cosh 界和 sliceChaos 的固定次同色筛选。cutContract、cutAverage 以二色分开 I,I′，randomLetters 随机化首色两符号和全域第三符号，parityPair 同时估两个多项式。typeBound 给精确常数的 4l 标量矩，frameWord、frameEstimate 压缩后覆盖 [l,4l]。

**原工程**　[`TypeForm.colorBound`](../lean4_exit1/PermExit1P1/TypeForm.lean#L69)（标量、覆盖） · [`TypeBound.typeBound`](../lean4_exit1/PermExit1P1/TypeBound.lean#L40)（标量、覆盖） · [`SchattenFrame.frameEstimate`](../lean4_exit1/PermExit1P1/SchattenFrame.lean#L12)（标量、覆盖） · [`WordRecovery.frameWord`](../lean4_exit1/PermExit1P1/WordRecovery.lean#L66)（标量、覆盖） · [`Khintchine.signMoment`](../lean4_exit1/PermExit1P1/Khintchine.lean#L77)（标量、覆盖） · [`SliceChaos.sliceChaos`](../lean4_exit1/PermExit1P1/SliceChaos.lean#L99)（标量、覆盖） · [`CutMatrix.cutContract`](../lean4_exit1/PermExit1P1/CutMatrix.lean#L26)（标量、覆盖） · [`CutMatrix.cutAverage`](../lean4_exit1/PermExit1P1/CutMatrix.lean#L86)（标量、覆盖） · [`TypeForm.randomLetters`](../lean4_exit1/PermExit1P1/TypeForm.lean#L39)（标量、覆盖） · [`ParityPair.parityPair`](../lean4_exit1/PermExit1P1/ParityPair.lean#L25)（标量、覆盖）

## 引理 23　Support and full trace

[英文原文 2552-2560](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2552) · [证明 2562-2580](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2562) · 本次核对为**吻合**

**前提与范围**　Π 为输入层正交投影，ran Q≤W，T 在输出层，S、pull 分母分别为 c_+、c_-。

**推导**　part1_2 以 rangePush 取得乘积包含。supportLower 在核外比较 g 与支撑逆，核上由 S≤T 消项，supportUpper 经逆平方根夹乘给秩界。adjointTrace、fullTrace、fourthTrace 由 balance 和多项式恒等式转移。traceReal 保证取实部与原式相等。

**原工程**　[`Transfer.part1_2`](../lean4_exit1/PermExit1P1/Transfer.lean#L149)（标量、覆盖） · [`Support.supportUpper`](../lean4_exit1/PermExit1P1/Support.lean#L118)（标量、覆盖） · [`Support.supportLower`](../lean4_exit1/PermExit1P1/Support.lean#L131)（标量、覆盖） · [`Transfer.rangePush`](../lean4_exit1/PermExit1P1/Transfer.lean#L49)（标量、覆盖） · [`Transfer.adjointTrace`](../lean4_exit1/PermExit1P1/Transfer.lean#L97)（标量、覆盖） · [`Transfer.fullTrace`](../lean4_exit1/PermExit1P1/Transfer.lean#L109)（标量、覆盖） · [`Transfer.fourthTrace`](../lean4_exit1/PermExit1P1/Transfer.lean#L128)（标量、覆盖） · [`ExchangeMatrix.traceReal`](../lean4_exit1/PermExit1P1/ExchangeMatrix.lean#L22)（标量、覆盖）

## 引理 24　Reversal and a stacked commutator

[英文原文 2582-2585](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2582) · [证明 2587-2669](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2587) · 本次核对为**分步推出**

**前提与范围**　同中央带，全空间先交换，最后限制到 j。只用 Qᵀ 收缩、分母可控、D 固定。

**推导**　orderedPair 反序，reverseSchur 给 3^d，stackedCommutator 给定 d 堆叠。forwardStack 使用掩码，重数分别为 2^D 和 D。siteBound 后依次用 cubicBound、slotSplit、OperatorCap.slots、orderedCommutator，restrictCubic 和 reduceResidual 保留原分母。

**原工程**　[`Reversal.reverseSchur`](../lean4_exit1/PermExit1P1/Reversal.lean#L65)（标量、覆盖） · [`Stack.stackedCommutator`](../lean4_exit1/PermExit1P1/Stack.lean#L62)（独立） · [`OrderedCommutator.orderedCommutator`](../lean4_exit1/PermExit1P1/OrderedCommutator.lean#L35)（标量、覆盖） · [`Reduction.projectionReduction`](../lean4_exit1/PermExit1P1/Reduction.lean#L36)（标量、覆盖） · [`Reversal.orderedPair`](../lean4_exit1/PermExit1P1/Reversal.lean#L84)（标量、覆盖） · [`ForwardStack.forwardStack`](../lean4_exit1/PermExit1P1/ForwardStack.lean#L18)（标量、覆盖） · [`Normalize.siteBound`](../lean4_exit1/PermExit1P1/Normalize.lean#L54)（标量、覆盖） · [`ProductComm.cubicBound`](../lean4_exit1/PermExit1P1/ProductComm.lean#L20)（标量、覆盖） · [`ProductComm.slotSplit`](../lean4_exit1/PermExit1P1/ProductComm.lean#L37)（标量、覆盖） · [`Compress.restrictCubic`](../lean4_exit1/PermExit1P1/Compress.lean#L31)（标量、覆盖） · [`Reduction.reduceResidual`](../lean4_exit1/PermExit1P1/Reduction.lean#L24)（标量、覆盖）

## 引理 25　Reduction to one exchange

[英文原文 2671-2674](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2671) · [证明 2676-2696](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2676) · 本次核对为**分步推出**

**前提与范围**　实 l>4，β≤1、β≤α，4l 与 2l 共用原窗口。D=1 不出现 (1,1)。

**推导**　projectionReduction 支付 O(v/N)，powerBounds 控制 g(T)-I 和平方，xFrame、highTrace、pairHolder 对投影乘积给 v^(1−1/l)。actualSymbol、noDouble 与 actualRemainder 分离真实低阶、常数和余项，tailFrame、remainderUniform 合并余项。

**原工程**　[`ActualRows.actualSymbol`](../lean4_exit1/PermExit1P1/ActualRows.lean#L92)（标量、覆盖） · [`HighTerms.highTrace`](../lean4_exit1/PermExit1P1/HighTerms.lean#L25)（标量、覆盖） · [`Reduction.projectionReduction`](../lean4_exit1/PermExit1P1/Reduction.lean#L36)（标量、覆盖） · [`HighUniform.remainderUniform`](../lean4_exit1/PermExit1P1/HighUniform.lean#L61)（标量、覆盖） · [`HighUniform.powerBounds`](../lean4_exit1/PermExit1P1/HighUniform.lean#L38)（标量、覆盖） · [`SchattenFrame.xFrame`](../lean4_exit1/PermExit1P1/SchattenFrame.lean#L83)（标量、覆盖） · [`PairHolder.pairHolder`](../lean4_exit1/PermExit1P1/PairHolder.lean#L42)（标量、覆盖） · [`ActualRows.noDouble`](../lean4_exit1/PermExit1P1/ActualRows.lean#L110)（标量、覆盖） · [`ActualRows.actualRemainder`](../lean4_exit1/PermExit1P1/ActualRows.lean#L123)（标量、覆盖） · [`SchattenFrame.tailFrame`](../lean4_exit1/PermExit1P1/SchattenFrame.lean#L110)（标量、覆盖）

## 引理 26　Rows and their joint fourth norm

[英文原文 2702-2712](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2702) · [证明 2714-2763](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2714) · 本次核对为**分步推出**

**前提与范围**　交换项含 xCoef 的真实系数，D≥2 才有第二项，固定二色、恢复后与合并两项均允许。l>4、N≤2n、log n≤l。

**推导**　swapNorm 与 actualSymbol 产生 fixedMat 和 varyingMat，Paper1.exchange_row_independent 验全部三符号。opEven 经 Hermitian 扩张到标量矩。probeWitness、heightMoment、jointFourth 通过排序求和估计矩，再由 part1_3、rowUniform 获单行和联合界。

**原工程**　[`RowBounds.part1_3`](../lean4_exit1/PermExit1P1/RowBounds.lean#L19)（标量、覆盖） · [`JointFourth.jointFourth`](../lean4_exit1/PermExit1P1/JointFourth.lean#L36)（标量、覆盖） · [`RowUniform.rowUniform`](../lean4_exit1/PermExit1P1/RowUniform.lean#L38)（标量、覆盖） · [`ActualRows.actualSymbol`](../lean4_exit1/PermExit1P1/ActualRows.lean#L92)（标量、覆盖） · [`ActualRows.swapNorm`](../lean4_exit1/PermExit1P1/ActualRows.lean#L15)（标量、覆盖） · [`ActualRows.fixedMat`](../lean4_exit1/PermExit1P1/ActualRows.lean#L75)（标量、覆盖） · [`ActualRows.varyingMat`](../lean4_exit1/PermExit1P1/ActualRows.lean#L76)（标量、覆盖） · [`RandomNorm.opEven`](../lean4_exit1/PermExit1P1/RandomNorm.lean#L12)（标量、覆盖） · [`OrderRows.probeWitness`](../lean4_exit1/PermExit1P1/OrderRows.lean#L67)（标量、覆盖） · [`RowOperator.heightMoment`](../lean4_exit1/PermExit1P1/RowOperator.lean#L79)（标量、覆盖）

**补充证明**　[`SBTrace.exchange_row_independent`](SBTrace.lean#L60)（独立）

## 引理 27　Projected trace and complement

[英文原文 2765-2773](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2765) · [证明 2775-2817](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2775) · 本次核对为**已核对**

**前提与范围**　与命题 1 同窗口。补估计取 D=2、l=2⌈log n⌉，足够大的 n 使其在窗内。允许 v=0 或 1。

**推导**　mixedSpec、pureVanish、rowMixed 和 mixWeightSpec 给秩质量与支配。rowCharge、jointCharge、singleExchange 取最小值。traceWindowReal 合并余项。meanMixComplement、fullTraceLoss、densityBounds 只扣一次全迹。complement_bound 在整个整数窗口给 min(v,1−v) 版。

**原工程**　[`ExchangeMatrix.singleExchange`](../lean4_exit1/PermExit1P1/ExchangeMatrix.lean#L55)（标量、覆盖） · [`TraceBounds.traceWindowReal`](../lean4_exit1/PermExit1P1/TraceBounds.lean#L18)（标量、覆盖） · [`TraceBounds.part1_4`](../lean4_exit1/PermExit1P1/TraceBounds.lean#L69)（标量、覆盖） · [`TraceLoss.densityBounds`](../lean4_exit1/PermExit1P1/TraceLoss.lean#L76)（标量、覆盖） · [`MixedProjector.mixedSpec`](../lean4_exit1/PermExit1P1/MixedProjector.lean#L29)（标量、覆盖） · [`Flip.pureVanish`](../lean4_exit1/PermExit1P1/Flip.lean#L67)（标量、覆盖） · [`ExchangeLoss.rowMixed`](../lean4_exit1/PermExit1P1/ExchangeLoss.lean#L22)（标量、覆盖） · [`ExchangeLoss.mixWeightSpec`](../lean4_exit1/PermExit1P1/ExchangeLoss.lean#L41)（标量、覆盖） · [`ExchangeRow.rowCharge`](../lean4_exit1/PermExit1P1/ExchangeRow.lean#L44)（标量、覆盖） · [`JointCharge.jointCharge`](../lean4_exit1/PermExit1P1/JointCharge.lean#L51)（标量、覆盖） · [`Mixing.meanMixComplement`](../lean4_exit1/PermExit1P1/Mixing.lean#L77)（标量、覆盖） · [`TraceLoss.fullTraceLoss`](../lean4_exit1/PermExit1P1/TraceLoss.lean#L54)（标量、覆盖）

**补充证明**　[`PComplement.complement_bound`](PComplement.lean#L21)（独立） · [`PProjected.projectedSchatten`](PProjected.lean#L85)（独立） · [`SBTrace.trace_product_real`](SBTrace.lean#L12)（独立）

## 引理 28　Iteration through full preimages

[英文原文 2846-2855](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2846) · [证明 2857-2875](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2857) · 本次核对为**分步推出**

**前提与范围**　固定特征零域、同一极大化空间 Y、s 在扩大窗口。Maximizer.iterate 对齐次 k 和任意 R′ 成立。塔估计需 0≤η≤n⁻²，q_J>0 固定。

**推导**　Maximizer.increment 源于分数极大。iterate 取 Y∩f⁻¹(E) 的全原像，以 commute 和 incrementRank 控制输出增量，允许零因子。iteratedUpper、highImageDensity 保留首步 JY。highRatio、highUpper 和 z≤(1+η)y 得式 (15)。

**原工程**　[`Maximizer.Maximizer.increment`](../lean4_exit1/PermExit1P2/Maximizer.lean#L20)（标量、覆盖） · [`Maximizer.Maximizer.iterate`](../lean4_exit1/PermExit1P2/Maximizer.lean#L33)（标量、覆盖） · [`Powers.iteratedUpper`](../lean4_exit1/PermExit1P2/Powers.lean#L25)（标量、覆盖） · [`LayerIteration.iterate`](../lean4_exit1/PermExit1P2/LayerIteration.lean#L40)（标量、覆盖） · [`HighInput.highUpper`](../lean4_exit1/PermExit1P2/HighInput.lean#L32)（标量、覆盖） · [`Linear.incrementRank`](../lean4_exit1/PermExit1P2/Linear.lean#L43)（标量、覆盖） · [`Powers.highImageDensity`](../lean4_exit1/PermExit1P2/Powers.lean#L36)（标量、覆盖） · [`LayerIteration.highRatio`](../lean4_exit1/PermExit1P2/LayerIteration.lean#L58)（标量、覆盖）

## 引理 29　Large entrance loss

[英文原文 2877-2887](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2877) · [证明 2889-2973](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2889) · 本次核对为**已核对**

**前提与范围**　非零物理因子，扩大窗口，正文另限 B≥n^(-1/8)。bigHead29 的 ¬Test2 分支对所有 B 成立。

**推导**　Link.coarseStart 取 η=0、b=3、c=1/32。路径和模式重加权，bad_cap、bad_coarse 控制偏离。Physical.paidBy、coarsePay、Link.coarseAt 按 coarseOrder=2⌈log n⌉ 吸收漂移并回到原输入。统一上界可用于两套端点。后续固定 C_b^sh=(2b+5)C(c)，在引理 11 的允许范围内。

**原工程**　[`GCoarse.bigHead29`](../lean4_exit1/PermExit1P2/GCoarse.lean#L15)（标量、覆盖） · [`GApplication.application`](../lean4_exit1/PermExit1P2/GApplication.lean#L36)（标量、覆盖） · [`TraceStart.coarseStart`](../lean4_exit1/PermExit1P2/TraceStart.lean#L21)（标量、覆盖） · [`DMixTail.bad_cap`](../lean4_exit1/PermExit1P2/DMixTail.lean#L74)（标量、覆盖） · [`DMixTail.bad_coarse`](../lean4_exit1/PermExit1P2/DMixTail.lean#L102)（标量、覆盖） · [`DDeficit.paidBy`](../lean4_exit1/PermExit1P2/DDeficit.lean#L23)（标量、覆盖） · [`DMixPay.coarsePay`](../lean4_exit1/PermExit1P2/DMixPay.lean#L46)（标量、覆盖） · [`Moments.coarseOrder`](../lean4_exit1/PermExit1P2/Moments.lean#L84)（标量、覆盖）

## 引理 30　A common order and slice entropy

[英文原文 2981-2998](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L2981) · [证明 3000-3106](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3000) · 本次核对为**分步推出**

**前提与范围**　0<a<1/100、am₀≥128、|s−m₀/2|≤am₀/32，平均秩亏≤w_av，Φ₁Y⊆Z_next。原板应用另用 sam 和小 B。

**推导**　room_of_window 给出窗口条件，Ground.neighbor 验证真乘积条件。reservePin、reserveAvg、On.choose、selectOrder 以剩余步数调整样本并选共用前缀。cap、commonLex15、common_order 同时控制整层三种边。layerEntropy 按位分裂，双向流为退出量的两倍。正文在原棋盘上代入 (3) 并放宽误差得到 (16)。rootEntropy 在严格极大化的应用中将相应的熵估计与首步估计、影损失界合并，给出根处的势函数不等式。

**原工程**　[`CommonLex.commonLex15`](../lean4_exit1/PermExit1P2/CommonLex.lean#L26)（标量、覆盖） · [`LexRoom.Room`](../lean4_exit1/PermExit1P2/LexRoom.lean#L23)（标量、覆盖） · [`LexRoom.Room.numbers`](../lean4_exit1/PermExit1P2/LexRoom.lean#L29)（标量、覆盖） · [`LexRoom.Room.window`](../lean4_exit1/PermExit1P2/LexRoom.lean#L49)（标量、覆盖） · [`GNeighbor.neighbor`](../lean4_exit1/PermExit1P2/GNeighbor.lean#L43)（标量、覆盖） · [`SwapEntropy.layerEntropy`](../lean4_exit1/PermExit1P2/SwapEntropy.lean#L85)（标量、覆盖） · [`LexReserve.reservePin`](../lean4_exit1/PermExit1P2/LexReserve.lean#L32)（标量、覆盖） · [`LexReserve.reserveAvg`](../lean4_exit1/PermExit1P2/LexReserve.lean#L69)（标量、覆盖） · [`LexOrder.selectOrder`](../lean4_exit1/PermExit1P2/LexOrder.lean#L23)（标量、覆盖） · [`RootLog.rootEntropy`](../lean4_exit1/PermExit1P2/RootLog.lean#L74)（标量、覆盖）

**补充证明**　[`PLemma30.room_of_window`](PLemma30.lean#L12)（独立） · [`PLemma30.common_order`](PLemma30.lean#L37)（独立）

## 引理 31　A logarithmic bound

[英文原文 3117-3122](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3117) · [证明 3124-3159](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3124) · 本次核对为**分步推出**

**前提与范围**　StrictMax 含 ¬Test2、小 B、原 Y_in 密度≤3/4、η=n⁻²、分数>B/n²。smallSpan=⌊√n⌋+1，需 l₀+2≤n 及扩大窗口。

**推导**　tinyStart 给 y>0 和 ω≤2yn⁻⁹⁸。Board.full 在标号像上取分离泛函，物理导数秩≥(l₀+2)² 且因子化后≤n。densityLow、densityUp 给 y/2≤x≤(2n)^l₀ y。finalStep、commonLex15、Tiny.entropyBound 与 tiny16 给对数界。

**原工程**　[`TinyBound.tiny16`](../lean4_exit1/PermExit1P2/TinyBound.lean#L22)（标量、覆盖） · [`TinyBoard.Board.full`](../lean4_exit1/PermExit1P2/TinyBoard.lean#L69)（标量、覆盖） · [`RootLog.rootEntropy`](../lean4_exit1/PermExit1P2/RootLog.lean#L74)（标量、覆盖） · [`Maximizer.tinyStart`](../lean4_exit1/PermExit1P2/Maximizer.lean#L112)（标量、覆盖） · [`TinyChain.densityLow`](../lean4_exit1/PermExit1P2/TinyChain.lean#L45)（标量、覆盖） · [`TinyChain.densityUp`](../lean4_exit1/PermExit1P2/TinyChain.lean#L60)（标量、覆盖） · [`TinyImage.finalStep`](../lean4_exit1/PermExit1P2/TinyImage.lean#L36)（标量、覆盖） · [`CommonLex.commonLex15`](../lean4_exit1/PermExit1P2/CommonLex.lean#L26)（标量、覆盖）

## 引理 32　Fixed positive density

[英文原文 3161-3167](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3161) · [证明 3169-3226](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3169) · 本次核对为**分步推出**

**前提与范围**　每个固定 b≥3，可令 n 下限依 b 变化。sam=2⁻¹⁶⁰⁰¹，固定同一 StrictMax，密度下界只用 b=3。

**推导**　momentOrder=2⌈log(n/y)⌉。rootEntropy、largeOrder 得高矩时 y≤C n^(3/4) Δ_b。Bill.row、quarter、joint 逐片截断，分 l≤n^(1/4) 与大矩阶，净幂 −3/40 与 −1/40。bad_fine、Physical.paidBy、finePay、part2_2 付费并取三步下界。

**原工程**　[`GFine.part2_2`](../lean4_exit1/PermExit1P2/GFine.lean#L26)（独立） · [`DMixPay.finePay`](../lean4_exit1/PermExit1P2/DMixPay.lean#L12)（标量、覆盖） · [`Moments.momentOrder`](../lean4_exit1/PermExit1P2/Moments.lean#L40)（标量、覆盖） · [`RootLog.rootEntropy`](../lean4_exit1/PermExit1P2/RootLog.lean#L74)（标量、覆盖） · [`MomentUse.largeOrder`](../lean4_exit1/PermExit1P2/MomentUse.lean#L44)（标量、覆盖） · [`DModelFee.quarter`](../lean4_exit1/PermExit1P2/DModelFee.lean#L37)（标量、覆盖） · [`DMixTail.bad_fine`](../lean4_exit1/PermExit1P2/DMixTail.lean#L137)（标量、覆盖） · [`DDeficit.paidBy`](../lean4_exit1/PermExit1P2/DDeficit.lean#L23)（标量、覆盖）

## 引理 33　A transposition with positive influence

[英文原文 3239-3245](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3239) · [证明 3247-3333](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3247) · 本次核对为**已核对**

**前提与范围**　0<ξ≤1/2，C_sw≥0。存在仅依赖这两个常数的 c>0，对所有 m′≥1、1/3≤s/m′≤2/3 和满足密度及有向退出率条件的指示函数，存在不同的 i,j 使换位影响量至少 c。

**推导**　downOnHarmonic、upInclusion 给特征值及 inclusionGram。poincare、upEnergy、edgeFourth、decTotal、fourthStep 降次，johnsonFourth 得显式四矩界。lowEnergy、varianceCap 逐块求和。exitEq、influenceEq 对齐整层有向边。johnsonBounds 提供大尺寸的界和阈值 M。small_slice_influence 用 poincare、swapEnergy 排除所有换位都不改变指示函数，再由 influenceEvent 和二项式上界给 2⁻ᴹ。transposition_influence 取两界的最小值，并以 exitEq 和 influenceEq 对齐到实际层。

**原工程**　[`JohnsonBounds.johnsonBounds`](../lean4_exit1/PermExit1P1/JohnsonBounds.lean#L20)（标量、覆盖） · [`JohnsonBounds.part1_5`](../lean4_exit1/PermExit1P1/JohnsonBounds.lean#L73)（标量、覆盖） · [`Fourth.johnsonFourth`](../lean4_exit1/PermExit1P1/Fourth.lean#L146)（标量、覆盖） · [`Influence.lowEnergy`](../lean4_exit1/PermExit1P1/Influence.lean#L88)（标量、覆盖） · [`DModelJohnson.johnson`](../lean4_exit1/PermExit1P2/DModelJohnson.lean#L95)（标量、覆盖） · [`Johnson.downOnHarmonic`](../lean4_exit1/PermExit1P1/Johnson.lean#L26)（标量、覆盖） · [`Johnson.upInclusion`](../lean4_exit1/PermExit1P1/Johnson.lean#L49)（标量、覆盖） · [`Johnson.inclusionGram`](../lean4_exit1/PermExit1P1/Johnson.lean#L82)（标量、覆盖） · [`Gap.poincare`](../lean4_exit1/PermExit1P1/Gap.lean#L91)（标量、覆盖） · [`EdgeEnergy.upEnergy`](../lean4_exit1/PermExit1P1/EdgeEnergy.lean#L17)（标量、覆盖） · [`EdgeEnergy.edgeFourth`](../lean4_exit1/PermExit1P1/EdgeEnergy.lean#L53)（标量、覆盖） · [`Fourth.decTotal`](../lean4_exit1/PermExit1P1/Fourth.lean#L96)（标量、覆盖） · [`Fourth.fourthStep`](../lean4_exit1/PermExit1P1/Fourth.lean#L31)（标量、覆盖） · [`Truncation.varianceCap`](../lean4_exit1/PermExit1P1/Truncation.lean#L72)（标量、覆盖） · [`DModelJohnson.exitEq`](../lean4_exit1/PermExit1P2/DModelJohnson.lean#L70)（标量、覆盖） · [`DModelJohnson.influenceEq`](../lean4_exit1/PermExit1P2/DModelJohnson.lean#L27)（标量、覆盖） · [`Swap.swapEnergy`](../lean4_exit1/PermExit1P1/Swap.lean#L134)（标量、覆盖） · [`Influence.influenceEvent`](../lean4_exit1/PermExit1P1/Influence.lean#L26)（独立）

**补充证明**　[`LJohnson.small_slice_influence`](LJohnson.lean#L11)（独立） · [`LJohnson.transposition_influence`](LJohnson.lean#L49)（独立）

## 引理 34　A positive present-minus-absent difference

[英文原文 3335-3346](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3335) · [证明 3348-3403](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3348) · 本次核对为**已核对**

**前提与范围**　四层同一乘法，n/2≤m′≤2n，固定 a,C′,ξ，Room 近半，活跃方向，ParentAndRepinLoss 含任意同侧子空间，平均秩亏≤1。其中 0<a<1/100，am′≥128，|u−m′/2|≤am′/32，0<ξ≤1/2，C′>0，D₃≤C′/n，p₀∈[ξ,1−ξ]，每步损失至多 1/n。

**推导**　Bill.johnson、Four.pricedUniform 供谱与价格。byThird 对第三点等于两个端点的情形单独取界，其余用三次换位。starLower 对所有伙伴取平均得到至少 Iᵢⱼ/3，selectSite 选择端点。mixGap 使用 b=3,L=1，一次推 5d⁺+65E，fixedMiss 用相邻维数比≤3。discrepancy 双向计数后 priceBound、gapTransfer、part2_3 导出正差。Four.window 将固定比例窗口转换为三步权重各至少 1/3、一次相邻比≤11/10 和偏移≤1/50，满足式 (8) 所用条件。

**原工程**　[`FourGap.part2_3`](../lean4_exit1/PermExit1P2/FourGap.lean#L36)（标量、覆盖） · [`FourPlan.fourUniform`](../lean4_exit1/PermExit1P2/FourPlan.lean#L37)（标量、覆盖） · [`OpeningWinner.winner`](../lean4_exit1/PermExit1P2/OpeningWinner.lean#L25)（标量、覆盖） · [`DModelJohnson.johnson`](../lean4_exit1/PermExit1P2/DModelJohnson.lean#L95)（标量、覆盖） · [`FourPricing.pricedUniform`](../lean4_exit1/PermExit1P2/FourPricing.lean#L25)（独立） · [`FourEdge.selectSite`](../lean4_exit1/PermExit1P2/FourEdge.lean#L35)（标量、覆盖） · [`StarSides.starLower`](../lean4_exit1/PermExit1P2/StarSides.lean#L71)（标量、覆盖） · [`FourBand.mixGap`](../lean4_exit1/PermExit1P2/FourBand.lean#L58)（标量、覆盖） · [`FourLift.fixedMiss`](../lean4_exit1/PermExit1P2/FourLift.lean#L46)（标量、覆盖） · [`StarRank.discrepancy`](../lean4_exit1/PermExit1P2/StarRank.lean#L60)（标量、覆盖） · [`FourPricing.priceBound`](../lean4_exit1/PermExit1P2/FourPricing.lean#L58)（标量、覆盖） · [`FourGap.gapTransfer`](../lean4_exit1/PermExit1P2/FourGap.lean#L16)（标量、覆盖） · [`StarSym.byThird`](../lean4_exit1/PermExit1P2/StarSym.lean#L57)（标量、覆盖） · [`FourBand.window`](../lean4_exit1/PermExit1P2/FourBand.lean#L24)（标量、覆盖）

## 引理 35　A fixed opening

[英文原文 3405-3415](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3405) · [证明 3417-3447](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3417) · 本次核对为**分步推出**

**前提与范围**　StrictMax 下先固定统一 c₀>0，再任意 ζ>0 选固定 T_opn≥1，n 充分大，可随 ζ 变化。

**推导**　openingFromThree 与 winner 利用均匀剩余秩亏和根三步界。Cursor.choose 取最大原始差。openingEstimate、openingMass 对 H₃ 折现后选一层，分中间且小差、大差和两端三项，由鞅和凹性传至末层。opening18、fixedOpening 保留容差量词。

**原工程**　[`GOpening.opening18`](../lean4_exit1/PermExit1P2/GOpening.lean#L44)（独立） · [`OpeningChain.openingMass`](../lean4_exit1/PermExit1P2/OpeningChain.lean#L24)（标量、覆盖） · [`OpeningWinner.winner`](../lean4_exit1/PermExit1P2/OpeningWinner.lean#L25)（标量、覆盖） · [`OpeningChain.openingFromThree`](../lean4_exit1/PermExit1P2/OpeningChain.lean#L50)（标量、覆盖） · [`Comparison.openingEstimate`](../lean4_exit1/PermExit1P2/Comparison.lean#L60)（标量、覆盖）

**补充证明**　[`POpening.fixedOpening`](POpening.lean#L55)（独立）

## 引理 36　Trials and stopping

[英文原文 3460-3474](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3460) · [证明 3476-3507](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3476) · 本次核对为**分步推出**

**前提与范围**　1/3<q<q′<1/2、ρ>0、q+(1−q)ρ<q′，固定 b≥3，T_opn+⌊n^(17/20)⌋=o(n)，底层均匀答案和独立整表。

**推导**　liveLoss 由 Bernoulli 抽样、固定大小秩亏与再钉条件得 32U/(ρ²n)≤8/(25n)，排除零方向。Cursor.liveBandOfSlices、justStoppedBound 区分首个停点仅有 D_b≥−b/n。跳过保留层，停止冻结。

**原工程**　[`Live.liveLoss`](../lean4_exit1/PermExit1P2/Live.lean#L33)（标量、覆盖） · [`Assembly.Cursor.liveBandOfSlices`](../lean4_exit1/PermExit1P2/Assembly.lean#L19)（标量、覆盖） · [`Branch.Cursor.justStoppedBound`](../lean4_exit1/PermExit1P2/Branch.lean#L86)（标量、覆盖）

## 引理 37　A bound for every flag table

[英文原文 3509-3516](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3509) · [证明 3518-3533](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3518) · 本次核对为**吻合**

**前提与范围**　固定 b≥3、任意表含停点。足够大 n 可同时用于 b 和 3，不对增长的 b 统一。

**推导**　tableReserveEventually 供固定 b。每次读的归一漂移≤22bH_b/n，跳过和停点无变。part2_4、everyTableWithRoots 折现至半，allTables 同一决策，everyFlagTable 扩至任意固定 b。三步总读费用含开局。

**原工程**　[`Assembly.allTables`](../lean4_exit1/PermExit1P2/Assembly.lean#L86)（标量、覆盖） · [`EveryTable.everyTableWithRoots`](../lean4_exit1/PermExit1P2/EveryTable.lean#L45)（标量、覆盖） · [`TreeBound.part2_4`](../lean4_exit1/PermExit1P2/TreeBound.lean#L122)（标量、覆盖）

**补充证明**　[`PTableLive.tableReserveEventually`](PTableLive.lean#L26)（独立） · [`PTable.everyFlagTable`](PTable.lean#L106)（独立）

## 例 5　The effect of selecting a good table

[英文原文 3535-3544](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3535) · 本次核对为**已核对**

**前提与范围**　两独立 Bernoulli(q) 旗，0<q<1，选择至多一次成功。此为独立的条件概率例子，不假设实际查询树出现这种相关性。

**推导**　two_flags 对四个状态给权。保留质量 1−q²，首成功概率 q(1−q)/(1−q²)=q/(1+q)，保留且首成功时次成功概率为零。

**补充证明**　[`PExamples.two_flags`](PExamples.lean#L72)（独立）

## 引理 38　A common cutoff before selection

[英文原文 3561-3572](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3561) · [证明 3578-3635](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3578) · 本次核对为**已核对**

**前提与范围**　固定正整数 L、给定开局及旗率，t∈[⌈n^(4/5)⌉,⌊n^(17/20)⌋)。在联合分布选 t 后选一张对所有路径有效的表。实际查询树使用引理 42 中同一套满足 EndPlan 条件的参数。

**推导**　CylinderLaw、jointFees、totalCoupling 给联合期望。harmonicCut 得 40C/(q log n)。badMassBound 后 selectGood、scoreCap、Paper1.conditional_score 给显式误差。jointSelection、ReadTree.cutoff、Ground.selection 为同一表，形式化组装带 EndPlan.loss，标量不等式本身无需最终小量条件。

**原工程**　[`Selection.jointSelection`](../lean4_exit1/PermExit1P2/Selection.lean#L112)（独立） · [`Cutoff.cutoff`](../lean4_exit1/PermExit1P2/Cutoff.lean#L85)（标量、覆盖） · [`GApplication.selection`](../lean4_exit1/PermExit1P2/GApplication.lean#L19)（标量、覆盖） · [`TreeScale.EndPlan`](../lean4_exit1/PermExit1P2/TreeScale.lean#L26)（标量、覆盖） · [`TreeScale.selectionError`](../lean4_exit1/PermExit1P2/TreeScale.lean#L126)（标量、覆盖） · [`LeafMean.siteBudget`](../lean4_exit1/PermExit1P2/LeafMean.lean#L76)（标量、覆盖） · [`Cutoff.jointFees`](../lean4_exit1/PermExit1P2/Cutoff.lean#L36)（标量、覆盖） · [`FlagBudget.totalCoupling`](../lean4_exit1/PermExit1P2/FlagBudget.lean#L91)（标量、覆盖） · [`Selection.harmonicCut`](../lean4_exit1/PermExit1P2/Selection.lean#L12)（标量、覆盖） · [`GoodFlags.badMassBound`](../lean4_exit1/PermExit1P2/GoodFlags.lean#L83)（标量、覆盖） · [`Selection.selectGood`](../lean4_exit1/PermExit1P2/Selection.lean#L38)（标量、覆盖） · [`Selection.scoreCap`](../lean4_exit1/PermExit1P2/Selection.lean#L70)（标量、覆盖）

**补充证明**　[`SBReturn.conditional_score`](SBReturn.lean#L10)（独立）

## 引理 39　Drift on skipped sites

[英文原文 3637-3644](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3637) · [证明 3646-3673](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3646) · 本次核对为**分步推出**

**前提与范围**　选定好表、t 与同一底层答案过程，末层集合可依赖答案，位于 Rᶜ 且大小≤常数·(T_opn+t)。实际查询树使用引理 42 中同一套满足 EndPlan 条件的参数。

**推导**　Cursor.signIdentity、bagDrift 对 4∑e 计账，bagBound 读付 4k/n 倍而跳过付一次。末端补负部后 scoreBudget 控未试集，part2_5、setsBound、avgMix_at_cutoff 给任意集合及 τ≤tauBudget/t，保留 t 而非仅 n^(-4/5)。

**原工程**　[`BagBound.bagBound`](../lean4_exit1/PermExit1P2/BagBound.lean#L90)（标量、覆盖） · [`SetLimit.part2_5`](../lean4_exit1/PermExit1P2/SetLimit.lean#L108)（标量、覆盖） · [`LeafMean.scoreBudget`](../lean4_exit1/PermExit1P2/LeafMean.lean#L78)（标量、覆盖） · [`DOutStake.avgMix`](../lean4_exit1/PermExit1P2/DOutStake.lean#L72)（标量、覆盖） · [`TreeScale.EndPlan`](../lean4_exit1/PermExit1P2/TreeScale.lean#L26)（标量、覆盖） · [`SkipPotential.signIdentity`](../lean4_exit1/PermExit1P2/SkipPotential.lean#L22)（标量、覆盖） · [`SkipPotential.bagDrift`](../lean4_exit1/PermExit1P2/SkipPotential.lean#L75)（标量、覆盖） · [`SetLimit.setsBound`](../lean4_exit1/PermExit1P2/SetLimit.lean#L87)（标量、覆盖） · [`DOutStake.tauBudget`](../lean4_exit1/PermExit1P2/DOutStake.lean#L70)（标量、覆盖）

**补充证明**　[`PDrift.avgMix_at_cutoff`](PDrift.lean#L19)（独立）

## 引理 40　The quadratic pattern weights

[英文原文 3681-3690](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3681) · [证明 3692-3744](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3692) · 本次核对为**分步推出**

**前提与范围**　固定 b=L+3、c=sam/2，每个实际叶子先过滤真实 JY，再取 H⊆Rᶜ，c₃|H|≤2|R|，h′+2≤u、h′+2+u≤m′。实际查询树使用引理 42 中同一套满足 EndPlan 条件的参数。

**推导**　finalQuad40、firstMoment、reverseAt、centeredLeaf 控制纯在场一阶矩。quadraticTangent 的支撑线应用于权比，cash、averaged 控均值。式 (23) 必用 DOutDebit 的 positiveAverage 与 byCursor 按非负上界控制正部，最后套 setsBound。

**原工程**　[`LeafCentered.centeredLeaf`](../lean4_exit1/PermExit1P2/LeafCentered.lean#L59)（标量、覆盖） · [`Tangent.quadraticTangent`](../lean4_exit1/PermExit1P2/Tangent.lean#L62)（标量、覆盖） · [`LeafPrice.cash`](../lean4_exit1/PermExit1P2/LeafPrice.lean#L34)（标量、覆盖） · [`LeafPrice.averaged`](../lean4_exit1/PermExit1P2/LeafPrice.lean#L49)（独立） · [`FinalQuad.finalQuad40`](../lean4_exit1/PermExit1P2/FinalQuad.lean#L52)（标量、覆盖） · [`TreeScale.EndPlan`](../lean4_exit1/PermExit1P2/TreeScale.lean#L26)（标量、覆盖） · [`DOutDebit.positiveAverage`](../lean4_exit1/PermExit1P2/DOutDebit.lean#L23)（标量、覆盖） · [`DOutDebit.byCursor`](../lean4_exit1/PermExit1P2/DOutDebit.lean#L66)（标量、覆盖） · [`PatternWeight.firstMoment`](../lean4_exit1/PermExit1P2/PatternWeight.lean#L57)（标量、覆盖） · [`LeafReverse.reverseAt`](../lean4_exit1/PermExit1P2/LeafReverse.lean#L24)（标量、覆盖） · [`SetLimit.setsBound`](../lean4_exit1/PermExit1P2/SetLimit.lean#L87)（标量、覆盖）

## 引理 41　Return to the original quadratic image

[英文原文 3746-3754](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3746) · [证明 3756-3857](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3756) · 本次核对为**已核对**

**前提与范围**　沿用同一套偏差窗口、固定开局及所选旗表与截点。0<ζ≤1，C_end 在选择 L 前固定。树级定理 returnedDensity 和 part2_6 还要求 EndPlan 的小量条件 loss，引理 42 的调用满足此条件。chosen_return 用于全局选定的方案。消去读、跳总量的标量步骤只要求选择界、返回界和下一次费用非负。

**推导**　按剩余抽样的条件尾概率逐步用 decrement、accumulated、pathUnion，处理随机终点的偏差。readReturn、outCompare、exactTrace、finishAlgebra 和 returnedDensity 控制换测度和非负损失。return_from_scores 消去 A、S，chosen_return 在实际选定的同一棵树上保留选择和返回两项误差。先选 C_end=8C_tr。paymentEventually 利用严格余量处理换权后的费用。

**原工程**　[`DOutFinal.returnedDensity`](../lean4_exit1/PermExit1P2/DOutFinal.lean#L34)（标量、覆盖） · [`GReturn.part2_6`](../lean4_exit1/PermExit1P2/GReturn.lean#L16)（独立） · [`GApplication.selection`](../lean4_exit1/PermExit1P2/GApplication.lean#L19)（标量、覆盖） · [`Comparison.returnContradiction`](../lean4_exit1/PermExit1P2/Comparison.lean#L88)（标量、覆盖） · [`TreeScale.EndPlan`](../lean4_exit1/PermExit1P2/TreeScale.lean#L26)（标量、覆盖） · [`TreeScale.selectionError`](../lean4_exit1/PermExit1P2/TreeScale.lean#L126)（标量、覆盖） · [`LeafMean.siteBudget`](../lean4_exit1/PermExit1P2/LeafMean.lean#L76)（标量、覆盖） · [`EndPlan.endUniform`](../lean4_exit1/PermExit1P2/EndPlan.lean#L40)（标量、覆盖） · [`ReturnScale.residual`](../lean4_exit1/PermExit1P2/ReturnScale.lean#L64)（标量、覆盖） · [`DOutPrice.combined`](../lean4_exit1/PermExit1P2/DOutPrice.lean#L12)（标量、覆盖） · [`DOutPrice.finalPayment`](../lean4_exit1/PermExit1P2/DOutPrice.lean#L16)（标量、覆盖） · [`DOutLimit.strictRoom`](../lean4_exit1/PermExit1P2/DOutLimit.lean#L65)（标量、覆盖） · [`DOutLimit.paymentLimit`](../lean4_exit1/PermExit1P2/DOutLimit.lean#L50)（标量、覆盖） · [`DOutGain.readBill`](../lean4_exit1/PermExit1P2/DOutGain.lean#L52)（标量、覆盖） · [`LogLimit.logProducts`](../lean4_exit1/PermExit1P2/LogLimit.lean#L15)（标量、覆盖） · [`ReadDrop.decrement`](../lean4_exit1/PermExit1P2/ReadDrop.lean#L19)（标量、覆盖） · [`ReadDrop.accumulated`](../lean4_exit1/PermExit1P2/ReadDrop.lean#L48)（标量、覆盖） · [`ReadUnion.pathUnion`](../lean4_exit1/PermExit1P2/ReadUnion.lean#L25)（标量、覆盖） · [`ReadUrn.rest`](../lean4_exit1/PermExit1P2/ReadUrn.lean#L20)（标量、覆盖） · [`ReturnScale.tailCap`](../lean4_exit1/PermExit1P2/ReturnScale.lean#L44)（标量、覆盖） · [`DOutJoint.fromJoint`](../lean4_exit1/PermExit1P2/DOutJoint.lean#L61)（标量、覆盖） · [`DOutLimit.paymentEventually`](../lean4_exit1/PermExit1P2/DOutLimit.lean#L73)（标量、覆盖） · [`DOutCharges.lastMass`](../lean4_exit1/PermExit1P2/DOutCharges.lean#L59)（标量、覆盖） · [`DOutGain.readReturn`](../lean4_exit1/PermExit1P2/DOutGain.lean#L55)（标量、覆盖） · [`DOutWeight.outCompare`](../lean4_exit1/PermExit1P2/DOutWeight.lean#L67)（标量、覆盖） · [`DOutTrace.exactTrace`](../lean4_exit1/PermExit1P2/DOutTrace.lean#L44)（标量、覆盖） · [`DOutPrice.finishAlgebra`](../lean4_exit1/PermExit1P2/DOutPrice.lean#L25)（标量、覆盖）

**补充证明**　[`SBReturn.return_from_scores`](SBReturn.lean#L23)（独立） · [`SBReturn.chosen_return`](SBReturn.lean#L37)（独立）

## 引理 42　Local growth

[英文原文 3859-3872](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3859) · [证明 3874-3940](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3874) · 本次核对为**已核对**

**前提与范围**　非零槽，未通过小像分支检验。两入口按标号计费，B<n^(−1/8)。扩展窗口先限输入密度≤3/4。反射到另一层时只对真实带内源使用同一损失 B。

**推导**　先用三步估计固定偏差和读费用，再由 endUniform、spanUniform 选择 L、旗率与 ζ，最后选长期参数、共同阈值、截点和表。application 取极大化空间，selection 和 returnContradiction 在误差预算内排除严格失败。halfInside 取半维子空间。highDensity 与 reflected 用互补配对只反射一次，scalar_growth 和 growth 分别实现标量臂与覆盖臂。

**原工程**　[`GApplication.application`](../lean4_exit1/PermExit1P2/GApplication.lean#L36)（标量、覆盖） · [`MergeGrowth.compare`](../lean4_exit1/PermExit1/MergeGrowth.lean#L92)（覆盖） · [`MergeGrowth.highDensity`](../lean4_exit1/PermExit1/MergeGrowth.lean#L103)（标量、覆盖） · [`MergeGrowth.growth`](../lean4_exit1/PermExit1/MergeGrowth.lean#L121)（覆盖） · [`MergeStep.step`](../lean4_exit1/PermExit1/MergeStep.lean#L24)（覆盖） · [`TreeScale.EndPlan`](../lean4_exit1/PermExit1P2/TreeScale.lean#L26)（标量、覆盖） · [`EndPlan.spanUniform`](../lean4_exit1/PermExit1P2/EndPlan.lean#L12)（标量、覆盖） · [`EndPlan.endUniform`](../lean4_exit1/PermExit1P2/EndPlan.lean#L40)（标量、覆盖） · [`ReservePlan.raisedChoice`](../lean4_exit1/PermExit1P2/ReservePlan.lean#L17)（标量、覆盖） · [`MergeDual.reflected`](../lean4_exit1/PermExit1/MergeDual.lean#L82)（标量、覆盖） · [`GOpening.validChoice`](../lean4_exit1/PermExit1P2/GOpening.lean#L32)（标量、覆盖） · [`Adapters.halfInside`](../lean4_exit1/PermExit1P3/Adapters.lean#L33)（标量、覆盖） · [`GApplication.selection`](../lean4_exit1/PermExit1P2/GApplication.lean#L19)（标量、覆盖） · [`Comparison.returnContradiction`](../lean4_exit1/PermExit1P2/Comparison.lean#L88)（标量、覆盖）

**补充证明**　[`PPassageGrowth.scalar_compare`](PPassageGrowth.lean#L58)（标量） · [`PPassageGrowth.scalar_growth`](PPassageGrowth.lean#L70)（标量） · [`PPassageGrowth.physical_step`](PPassageGrowth.lean#L107)（标量）

## 引理 43　Comparison of radicals below the middle

[英文原文 3956-3965](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3956) · [证明 3967-3994](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3967) · 本次核对为**分步推出**

**前提与范围**　特征零域，单项各槽非零，允许线性相关。2j≤n，整数 v≤Htrue。

**推导**　regularLetter 和 scaleSq 将乘子归一。onesValue 给出补集坐标，avoidLower 以非零二项式系数下推避交和，avoidInvert 容斥反演。由 complementInjective、lowImage、outer_rank、Htrue_add_inner 和 lowPrice 依次得两像维数比较、l≤d′、v+2l≤C 及 μ 不等式。整个推导在原域内进行。

**原工程**　[`MergeLow.lowImage`](../lean4_exit1/PermExit1/MergeLow.lean#L103)（标量、覆盖） · [`MergeSlots.lowPrice`](../lean4_exit1/PermExit1/MergeSlots.lean#L81)（标量、覆盖） · [`Roots.Htrue_add_inner`](../lean4_exit1/PermExit1/Roots.lean#L38)（标量、覆盖） · [`F1.outer_rank`](../lean4_exit1/PermExit1/F1.lean#L16)（标量、覆盖） · [`MergeLow.regularLetter`](../lean4_exit1/PermExit1/MergeLow.lean#L43)（标量、覆盖） · [`MergeLow.scaleSq`](../lean4_exit1/PermExit1/MergeLow.lean#L18)（标量、覆盖） · [`F3Ones.onesValue`](../lean4_exit1/PermExit1/F3Ones.lean#L108)（标量、覆盖） · [`F3Ones.avoidLower`](../lean4_exit1/PermExit1/F3Ones.lean#L15)（标量、覆盖） · [`F3Ones.avoidInvert`](../lean4_exit1/PermExit1/F3Ones.lean#L56)（标量、覆盖） · [`F3Ones.complementInjective`](../lean4_exit1/PermExit1/F3Ones.lean#L138)（标量、覆盖）

## 引理 44　Passage through both quotients

[英文原文 3996-3998](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L3996) · [证明 4002-4070](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4002) · 本次核对为**分步推出**

**前提与范围**　n≥Passage.start，任意非零乘积族与任意顺序，无需目标展开等式。两条带和两种商共用同一前驱集。单点版仅要求当前槽非零。

**推导**　accounting 和 physical_step 保留两个逆像，再在端点平均。这里用到 Γ≤5。小像分支中，每个 g≥−n⁻¹² 最多计 2n 次。其余由粗分支排除坏情况，大 B 时损失至多 B/2，小 B 时 lastArrows 得 Γ≤(36n²+11)P≤100n²P。passage_at 和 passage_in_every_order 给出逐项界。末两箭头第一步的输入是 V_{i,p−2} 的内逆像，输出是 N_{ip} 的内逆像，再对端点距离用 Lipschitz 界。

**原工程**　[`Position.lastArrows`](../lean4_exit1/PermExit1P3/Position.lean#L67)（标量）

**补充证明**　[`PPassagePosition.accounting`](PPassagePosition.lean#L74)（标量） · [`PPassage.passage_at`](PPassage.lean#L70)（标量） · [`PPassage.passage_in_every_order`](PPassage.lean#L105)（独立） · [`PSumPassage.cumulative_insert`](PSumPassage.lean#L75)（标量） · [`PSumPassage.sum_passage`](PSumPassage.lean#L117)（标量） · [`PPassageGrowth.physical_step`](PPassageGrowth.lean#L107)（标量）

## 引理 45　Exhaustive partition

[英文原文 4076-4081](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4076) · [证明 4083-4099](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4083) · 本次核对为**吻合**

**前提与范围**　n≥3，按真实宽度划分 w≤r 与 r<w≤⌊.562n⌋。FullAt 同时要求单项内部槽线性独立和完整二次像。其余按加宽窗口内全部层含端点的小像测试分类。

**推导**　MergeBook 中 reads 的 shrink 字段以读数核的包含关系保证前驱增多时增量不升。greedy、partition44、Split44.ordered 与 Arrange.index、part、high_test、high_first 给出同一枚举与同一前驱，严格 2v>C 者在先，等号归低位。

**原工程**　[`Order.partition44`](../lean4_exit1/PermExit1P3/Order.lean#L146)（标量） · [`Transition.classify`](../lean4_exit1/PermExit1P3/Transition.lean#L53)（标量） · [`MergeBook.reads`](../lean4_exit1/PermExit1/MergeBook.lean#L88)（标量） · [`Order.greedy`](../lean4_exit1/PermExit1P3/Order.lean#L58)（标量） · [`Order.Split44.ordered`](../lean4_exit1/PermExit1P3/Order.lean#L135)（标量）

**补充证明**　[`PArrange.index`](PArrange.lean#L13)（标量） · [`PArrange.part`](PArrange.lean#L61)（标量） · [`PArrange.high_first`](PArrange.lean#L78)（标量） · [`PTransport.high_test`](PTransport.lean#L56)（标量） · [`PTransport.split`](PTransport.lean#L70)（标量） · [`PArrange.before`](PArrange.lean#L40)（标量）

## 引理 46　Extension on the full input

[英文原文 4126-4150](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4126) · [证明 4152-4195](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4152) · 本次核对为**分步推出**

**前提与范围**　同一标量表与高位在先的顺序，p+2=h<n。E 在 L_pre 上联合读出，U 是全部高位 Φ 的直和。模对任意父项定义，提升结论仅用于高父项。νₚ 和 νₕ 是高位上各个内商映射的直和，允许高位为空。

**推导**　projection 保证 EH₀=νₚΠ。error_le 给出 J*θ*+低位 b_h 之和+q_h。liftedHigh、tensorError、extend 先在整个 U 上构造映射，markDescend 使三次关系下降，再由 extension_all 与 scalar_extension 限制至满足消灭条件的子空间。

**原工程**　[`F3Extend.liftedHigh`](../lean4_exit1/PermExit1/F3Extend.lean#L53)（标量、覆盖） · [`F3Extend.tensorError`](../lean4_exit1/PermExit1/F3Extend.lean#L76)（标量、覆盖） · [`F3Extend.extend`](../lean4_exit1/PermExit1/F3Extend.lean#L115)（标量、覆盖） · [`F3Mark.markDescend`](../lean4_exit1/PermExit1/F3Mark.lean#L94)（标量、覆盖） · [`MergeHigh.data`](../lean4_exit1/PermExit1/MergeHigh.lean#L106)（标量、覆盖） · [`MergeHigh.error_le`](../lean4_exit1/PermExit1/MergeHigh.lean#L160)（标量、覆盖）

**补充证明**　[`PHigh.projection`](PHigh.lean#L87)（标量） · [`PExtension.scalar_extension`](PExtension.lean#L56)（独立） · [`PExtension.extension_all`](PExtension.lean#L25)（独立）

## 引理 47　Axis and determinant relations

[英文原文 4201-4208](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4201) · [证明 4210-4238](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4210) · 本次核对为**吻合**

**前提与范围**　标记模中 x_f=0，a,b 共行或共列且允许 a=b，g 为任意格点，三阶行列式任取。

**推导**　sameAxisSkew、parallelSkew、W1 证明轴向三次式。wedgeRel、wedgeShift、wedgeDet、detTranspose 将两种方向合并并除以 2，W2 得行列式乘任意一格。W1_all、W2_all 覆盖超出层数时的零值。

**原工程**　[`F3Axis.W1`](../lean4_exit1/PermExit1/F3Axis.lean#L76)（标量、覆盖） · [`F3Wedge.W2`](../lean4_exit1/PermExit1/F3Wedge.lean#L88)（标量、覆盖） · [`F3Vanish.W1_all`](../lean4_exit1/PermExit1/F3Vanish.lean#L32)（标量、覆盖） · [`F3Vanish.W2_all`](../lean4_exit1/PermExit1/F3Vanish.lean#L38)（标量、覆盖） · [`F3Axis.sameAxisSkew`](../lean4_exit1/PermExit1/F3Axis.lean#L33)（标量、覆盖） · [`F3Axis.parallelSkew`](../lean4_exit1/PermExit1/F3Axis.lean#L47)（标量、覆盖） · [`F3Wedge.wedgeRel`](../lean4_exit1/PermExit1/F3Wedge.lean#L24)（标量、覆盖） · [`F3Wedge.wedgeShift`](../lean4_exit1/PermExit1/F3Wedge.lean#L48)（标量、覆盖） · [`F3Wedge.wedgeDet`](../lean4_exit1/PermExit1/F3Wedge.lean#L73)（标量、覆盖） · [`F3Wedge.detTranspose`](../lean4_exit1/PermExit1/F3Wedge.lean#L84)（标量、覆盖） · [`F3Supports.sameAxis`](../lean4_exit1/PermExit1/F3Supports.lean#L12)（标量、覆盖）

## 引理 48　Squared rectangles

[英文原文 4243-4248](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4243) · [证明 4250-4273](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4250) · 本次核对为**吻合**

**前提与范围**　任意两行 i,j 与列 a,c,b，x_f′=0。允许交换行及整体转置。

**推导**　parallelSkew、rectParallel 和 rectSkew 在标记模中交换同轴因子，W3 导出 Δ_ac²u_b h_f′=0。W3_all 以方向参数覆盖转置，换行由 i,j 的任意性给出。

**原工程**　[`F3Rect.W3`](../lean4_exit1/PermExit1/F3Rect.lean#L72)（标量、覆盖） · [`F3Vanish.W3_all`](../lean4_exit1/PermExit1/F3Vanish.lean#L44)（标量、覆盖） · [`F3Axis.parallelSkew`](../lean4_exit1/PermExit1/F3Axis.lean#L47)（标量、覆盖） · [`F3Rect.rectParallel`](../lean4_exit1/PermExit1/F3Rect.lean#L42)（标量、覆盖） · [`F3Rect.rectSkew`](../lean4_exit1/PermExit1/F3Rect.lean#L58)（标量、覆盖）

## 引理 49　Exhaustion of high positions

[英文原文 4275-4282](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4275) · [证明 4289-4377](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4289) · 本次核对为**分步推出**

**前提与范围**　单项非 Full，100 dim Φ_ip>99C_p，|2p−n|≤6。Paper1.witness_window 在 n≥1000 覆盖整个窗口，自动满足 p≥5 与 p+5≤n，无高位前驱或额外非零假设。

**推导**　witness_window 直接处理整个窗口。deletion_window 给出逐次保留 .48，.48³/2>.01 排除短关系，nonzeroWitness 经轴向、threeEdges 或 rectOrThird 得三次或五次字。wordLower、restrictWord、inflateBound 和 witnessDim 用 .48⁵>.02 推出 C_p≤100n⁵ dim U，killsSpace 同时覆盖所有核方向和二次算子。sameAxis 允许重合，故否定所有非零轴向字时取 b=a 得 xₐ³=0。

**原工程**　[`F3Witness.nonzeroWitness`](../lean4_exit1/PermExit1/F3Witness.lean#L12)（标量、覆盖） · [`F3Witness.witness`](../lean4_exit1/PermExit1/F3Witness.lean#L50)（标量、覆盖） · [`F3WitnessDim.witnessDim`](../lean4_exit1/PermExit1/F3WitnessDim.lean#L100)（标量、覆盖） · [`Sizes.Tall.boards`](../lean4_exit1/PermExit1P3/Sizes.lean#L107)（标量） · [`F3Tree.threeEdges`](../lean4_exit1/PermExit1/F3Tree.lean#L52)（标量、覆盖） · [`F3Fifth.rectOrThird`](../lean4_exit1/PermExit1/F3Fifth.lean#L121)（标量、覆盖） · [`F3WitnessDim.wordLower`](../lean4_exit1/PermExit1/F3WitnessDim.lean#L17)（标量、覆盖） · [`F3WitnessDim.restrictWord`](../lean4_exit1/PermExit1/F3WitnessDim.lean#L45)（标量、覆盖） · [`F3WitnessDim.inflateBound`](../lean4_exit1/PermExit1/F3WitnessDim.lean#L70)（标量、覆盖） · [`F3Propagation.killsSpace`](../lean4_exit1/PermExit1/F3Propagation.lean#L75)（标量、覆盖） · [`F3Supports.sameAxis`](../lean4_exit1/PermExit1/F3Supports.lean#L12)（标量、覆盖）

**补充证明**　[`SCWitness.witness_window`](SCWitness.lean#L31)（独立）

## 引理 50　One subboard

[英文原文 4379-4387](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4379) · [证明 4389-4429](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4389) · 本次核对为**分步推出**

**前提与范围**　同一误差空间，b=⌊√n⌋+1，n<b²，b≤n−p，n<(n−p−1)²。可取引理 49 全部见证，亦可取任意满足相同消灭条件的子空间。

**推导**　derivedSpace 是真实元组中全部二阶读数落在 Op₁𝓔 的子空间。derivedBound、kernelDir、cutBoard、oneBoard、daggerPolar 控制单板。boardAverage、hitChoose、boardBound 对一块公共板平均，用 J*≤n⁴ 得 b²n⁶9ᵇ dim 𝓔。先将真实元组用标量权求和得到 Y′，再在同一子板上测试。

**原工程**　[`F3OneBoard.oneBoard`](../lean4_exit1/PermExit1/F3OneBoard.lean#L110)（标量、覆盖） · [`F3OneBoard.daggerPolar`](../lean4_exit1/PermExit1/F3OneBoard.lean#L124)（标量、覆盖） · [`MergeJoint.boardBound`](../lean4_exit1/PermExit1/MergeJoint.lean#L133)（标量、覆盖） · [`Core.Jstar_le_pow4`](../lean4_exit1/PermExit1P3C/Core.lean#L1201)（标量、覆盖） · [`F3Pivots.boardAverage`](../lean4_exit1/PermExit1/F3Pivots.lean#L145)（标量、覆盖） · [`F3Pivots.boardPivots`](../lean4_exit1/PermExit1/F3Pivots.lean#L85)（标量、覆盖） · [`F3Pivots.boardDetect`](../lean4_exit1/PermExit1/F3Pivots.lean#L112)（标量、覆盖） · [`F3Derived.derivedSpace`](../lean4_exit1/PermExit1/F3Derived.lean#L66)（标量、覆盖） · [`F3Derived.derivedBound`](../lean4_exit1/PermExit1/F3Derived.lean#L85)（标量、覆盖） · [`F3OneBoard.kernelDir`](../lean4_exit1/PermExit1/F3OneBoard.lean#L18)（标量、覆盖） · [`F3OneBoard.cutBoard`](../lean4_exit1/PermExit1/F3OneBoard.lean#L50)（标量、覆盖） · [`MergeJoint.hitChoose`](../lean4_exit1/PermExit1/MergeJoint.lean#L123)（标量、覆盖）

## 引理 51　The cost of the partition

[英文原文 4431-4444](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4431) · [证明 4446-4497](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4446) · 本次核对为**分步推出**

**前提与范围**　同一标量表、划分和前驱，低位含 2v=C。MergeMark.witnesses 在 100v>99C 时取见证，否则允许取零。保留按 dim Φ 选见证的较强版本。

**推导**　由 v≤H≤dim Φ 保证见证存在。sameResponse、rankDiscard、priorSave、witnessSave 在同一核中令前驱依次为零，两项节省只取最大值。eliminateHigh、markGap、jointBound、partition_gaps 分别控两缺口，fee_eq、paid、marked 用同一 q_h 与 θ*,ψ* 给出 (25) 两费用界及 L=n³²·9^(b_*)。

**原工程**　[`Mark.markGap`](../lean4_exit1/PermExit1P3/Mark.lean#L71)（标量、覆盖） · [`MergeMark.mark`](../lean4_exit1/PermExit1/MergeMark.lean#L52)（标量、覆盖） · [`MergeTri.sameResponse`](../lean4_exit1/PermExit1/MergeTri.lean#L81)（标量、覆盖） · [`MergeTri.rankDiscard`](../lean4_exit1/PermExit1/MergeTri.lean#L95)（标量、覆盖） · [`MergeTri.priorSave`](../lean4_exit1/PermExit1/MergeTri.lean#L143)（标量、覆盖） · [`MergeTri.witnessSave`](../lean4_exit1/PermExit1/MergeTri.lean#L122)（标量、覆盖） · [`Mark.eliminateHigh`](../lean4_exit1/PermExit1P3/Mark.lean#L41)（标量、覆盖） · [`MergeJoint.jointBound`](../lean4_exit1/PermExit1/MergeJoint.lean#L63)（标量、覆盖） · [`MergeMark.witnesses`](../lean4_exit1/PermExit1/MergeMark.lean#L27)（标量、覆盖）

**补充证明**　[`PGap.partition_gaps`](PGap.lean#L18)（标量） · [`PCompare.sums`](PCompare.lean#L40)（标量） · [`PCompare.low_sum`](PCompare.lean#L58)（标量） · [`PPaid.fee_eq`](PPaid.lean#L25)（标量） · [`PPaid.paid`](PPaid.lean#L78)（标量） · [`PMark.marked`](PMark.lean#L17)（标量）

## 引理 52　Binomial tail and binary entropy bounds

[英文原文 4518-4533](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4518) · [证明 4535-4580](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4535) · 本次核对为**分步推出**

**前提与范围**　n≥2，整数 0≤u≤⌊n/2⌋ 含空积。截点取 ⌊.39n⌋，宽度取 ⌊.562n⌋。

**推导**　central_product、gaussian 证明精确乘积及尾界。binomial_entropy_bounds 和 E_rat_1000_lt_970、Q_rat_952_bounds、Q_rat_890_bounds 给出有理数比较。按 padded、blockLog 和 Entropy.bounds 用相邻千位整块处理取整，三指数分别为 −.03、−.0001、−.0494，余项均可取 4000 ln n。

**原工程**　[`NumericBase.binomial_tail_exp`](../lean4_exit1/PermExit1P3C/NumericBase.lean#L482)（覆盖） · [`NumericBase.binomial_entropy_bounds`](../lean4_exit1/PermExit1P3C/NumericBase.lean#L700)（覆盖） · [`NumericBase.E_rat_1000_lt_970`](../lean4_exit1/PermExit1P3C/NumericBase.lean#L852)（覆盖） · [`NumericBase.Q_rat_890_bounds`](../lean4_exit1/PermExit1P3C/NumericBase.lean#L931)（覆盖） · [`NumericT.mid_ratio_bound`](../lean4_exit1/PermExit1P3C/NumericT.lean#L1111)（覆盖） · [`NumericT.tailCoeff_lt_quarter`](../lean4_exit1/PermExit1P3C/NumericT.lean#L1171)（覆盖） · [`Gauss.gaussian`](../lean4_exit1/PermExit1P3/Gauss.lean#L32)（标量） · [`Pad.padded`](../lean4_exit1/PermExit1P3/Pad.lean#L12)（标量） · [`Rate.blockLog`](../lean4_exit1/PermExit1P3/Rate.lean#L51)（标量） · [`NumericBase.Q_rat_952_bounds`](../lean4_exit1/PermExit1P3C/NumericBase.lean#L864)（覆盖）

**补充证明**　[`PEntropy.central_product`](PEntropy.lean#L11)（独立） · [`PEntropy.bounds`](PEntropy.lean#L43)（独立） · [`PTailRate.tail_rate`](PTailRate.lean#L27)（独立）

## 引理 53　A single central pairing

[英文原文 4582-4595](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4582) · [证明 4597-4635](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4597) · 本次核对为**分步推出**

**前提与范围**　非零权重的实际标量展开。只计一个中央松弛量，r=h 时仍有两份标号端点。批次在同一顺序中连续。

**推导**　pairBound 在空子集时用 I_h^P 的真实读像与左像正交，得 z_r+k_h≤∑H。fill、pairing、account51 给出 σ≥0 与 (26)。insert_bill、sum_walk 和 armTelescope 逐项相消得 (27)，boardContact、delete 给出归一接触量单调性。直接标量路线用 Tail.pairing 取得配对所需的整族接触与中间秩界。

**原工程**　[`Account.account51`](../lean4_exit1/PermExit1P3/Account.lean#L76)（标量） · [`Account.armTelescope`](../lean4_exit1/PermExit1P3/Account.lean#L19)（标量） · [`MergePair.complement`](../lean4_exit1/PermExit1/MergePair.lean#L53)（标量） · [`MergeContact.delete`](../lean4_exit1/PermExit1/MergeContact.lean#L48)（标量、覆盖） · [`MergeBook.boardContact`](../lean4_exit1/PermExit1/MergeBook.lean#L78)（标量） · [`F3Delete.deleteStep`](../lean4_exit1/PermExit1/F3Delete.lean#L87)（标量、覆盖） · [`F3Delete.deleteBoards`](../lean4_exit1/PermExit1/F3Delete.lean#L64)（标量、覆盖） · [`F3Delete.upperDelete`](../lean4_exit1/PermExit1/F3Delete.lean#L40)（标量、覆盖） · [`F3Delete.contactImage`](../lean4_exit1/PermExit1/F3Delete.lean#L136)（标量、覆盖）

**补充证明**　[`PScalarBandPair.pairBound`](PScalarBandPair.lean#L104)（标量） · [`PScalarMin.pairing`](PScalarMin.lean#L34)（独立） · [`PSumPassage.insert_bill`](PSumPassage.lean#L56)（标量） · [`PSumPassage.sum_walk`](PSumPassage.lean#L93)（标量） · [`PTail.pairing`](PTail.lean#L20)（标量） · [`PScalarMin.fill`](PScalarMin.lean#L19)（独立）

## 引理 54　Early and late sources

[英文原文 4641-4661](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4641) · [证明 4663-4697](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4663) · 本次核对为**吻合**

**前提与范围**　同一顺序先 X 后 D，D 逐项 Full。截点在 ⌊.39n⌋ 和其后继中依臂的奇偶性选取。

**推导**　PScalarBandFull 中的 fullInput、earlyLate27 和 equation28 在早段单看 D、晚段看 X 后 D。sum_passage 与 chargeBand 对 H 计费，两误差均乘同一 R_p(D₁)/d。equations28_30 得 η₀=(2^(−.02n)+8n exp(−16√n))L≤exp(−12√n) 与 η₀A*≤总增益/2。

**原工程**　[`Full.earlyLate27`](../lean4_exit1/PermExit1P3/Full.lean#L47)（标量） · [`Batch.chargeBand`](../lean4_exit1/PermExit1P3/Batch.lean#L40)（标量） · [`Early.early53`](../lean4_exit1/PermExit1P3/Early.lean#L40)（标量） · [`Eventual.Tall.transferBound`](../lean4_exit1/PermExit1P3/Eventual.lean#L50)（标量）

**补充证明**　[`PScalarBandFull.fullInput`](PScalarBandFull.lean#L75)（标量） · [`PScalarBandFull.equation28`](PScalarBandFull.lean#L122)（独立） · [`PScalarBandPair.batch`](PScalarBandPair.lean#L172)（标量） · [`PScalarBandBounds.equations28_30`](PScalarBandBounds.lean#L21)（独立） · [`PSumPassage.sum_passage`](PSumPassage.lean#L117)（标量）

## 引理 55　The stronger of two bounds

[英文原文 4699-4711](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4699) · [证明 4713-4750](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4713) · 本次核对为**分步推出**

**前提与范围**　固定同一个 σ 和 X，宽度至多 ⌊.562n⌋。两端接触非负，即使 r=h 也按标号分别求和。

**推导**　restrictPair、restrictPairOther 和 centralMin 给出两个上界的最小值。width_both、equation29 与 equations28_30 控制 (G+d) 项及两端接触，得 2^(−n/20000) 衰减和 (30)。centralBatch、early53 只用 r 端亦足够，不叠加两个松弛量。

**原工程**　[`Batch.centralBatch`](../lean4_exit1/PermExit1P3/Batch.lean#L14)（标量） · [`Width.width28`](../lean4_exit1/PermExit1P3/Width.lean#L20)（标量） · [`Mid.Tall.middle`](../lean4_exit1/PermExit1P3/Mid.lean#L54)（标量） · [`Early.early53`](../lean4_exit1/PermExit1P3/Early.lean#L40)（标量）

**补充证明**　[`PWidth.width_both`](PWidth.lean#L12)（独立） · [`PScalarBand.equation29`](PScalarBand.lean#L105)（独立） · [`PScalarMin.centralMin`](PScalarMin.lean#L77)（独立） · [`PScalarBandBounds.equations28_30`](PScalarBandBounds.lean#L21)（独立） · [`PScalarMin.restrictPairOther`](PScalarMin.lean#L52)（独立） · [`PScalarBandPair.restrictPair`](PScalarBandPair.lean#L144)（标量） · [`PScalarBand.widthInput`](PScalarBand.lean#L100)（标量） · [`PScalarBandPair.batch`](PScalarBandPair.lean#L172)（标量） · [`PScalarBand.narrowWidth`](PScalarBand.lean#L70)（标量）

## 引理 56　Before relaxing the height cost

[英文原文 4761-4783](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4761) · [证明 4785-4806](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4785) · 本次核对为**分步推出**

**前提与范围**　同一小像子族 S₀ 与尾部 V，q_h=k_h(M)−k_h(A₁)。端点费用按标号区分，中央高度仍只收一次。

**推导**　small_ranks、small_height 和 rawHeight54 保留 D₀|S₀| 与两个端点增量。由 D₀>3n⁻⁴、8n⁻¹⁹J*≤n⁻⁵ 分拆 q_h，relaxHeight54 丢弃负项后只损失 2n⁻⁴κ̂₊。Book.splitXi 和 Direct.of_marked 得 (31)。

**原工程**　[`Early.rawHeight54`](../lean4_exit1/PermExit1P3/Early.lean#L77)（标量） · [`Early.relaxHeight54`](../lean4_exit1/PermExit1P3/Early.lean#L99)（标量） · [`Account.splitXi`](../lean4_exit1/PermExit1P3/Account.lean#L105)（标量）

**补充证明**　[`PSmall.rank_union`](PSmall.lean#L22)（标量） · [`PSmall.small_ranks`](PSmall.lean#L42)（标量） · [`PSmall.small_height`](PSmall.lean#L70)（独立） · [`PDirect.of_marked`](PDirect.lean#L45)（标量） · [`PDirect.physical`](PDirect.lean#L139)（标量）

## 引理 57　Strict tail bound

[英文原文 4808-4820](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4808) · [证明 4822-4837](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4822) · 本次核对为**吻合**

**前提与范围**　同一预算中的两臂总和与宽度≤r 的 V，允许空尾部。严格系数界在充分大 n 下使用。

**推导**　normalizedGap、switchOnce 仅一次从 I_p^F(C) 作用于 P 转到 Z_{r+2}(V)。strictTail55、strict_tail 和 strict_tail_large 给 (32)。tail_rate、tail_rate_strict 控制严格小于 1/2 的系数，结合 T(V)≥d|V|/2 得预算非正。空尾部两边为零。

**原工程**　[`Strict.strictTail55`](../lean4_exit1/PermExit1P3/Strict.lean#L76)（标量） · [`Switch.switchOnce`](../lean4_exit1/PermExit1P3/Switch.lean#L34)（标量） · [`Switch.strictTail55Physical`](../lean4_exit1/PermExit1P3/Switch.lean#L43)（独立） · [`Tail.strictC11`](../lean4_exit1/PermExit1P3/Tail.lean#L69)（标量） · [`Strict.normalizedGap`](../lean4_exit1/PermExit1P3/Strict.lean#L25)（标量）

**补充证明**　[`PTail.strict_tail`](PTail.lean#L126)（独立） · [`PTail.strict_tail_large`](PTail.lean#L136)（独立） · [`PTailRate.tail_rate_strict`](PTailRate.lean#L71)（独立） · [`PDirect.of_marked`](PDirect.lean#L45)（标量） · [`PTailRate.tail_rate`](PTailRate.lean#L27)（独立） · [`PTailMaps.input`](PTailMaps.lean#L127)（标量） · [`PDirect.physical`](PDirect.lean#L139)（标量）

## 引理 58　The signed expansion over the original field

[英文原文 4843-4851](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4843) · [证明 4853-4865](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4853) · 本次核对为**分步推出**

**前提与范围**　特征零域任意 n≥2，任意共同行单位及任一方向。Paper1.signed_expansion 直接覆盖 n=2。

**推导**　先由 glynn_word、glynn_sum 验证初始列字，再用 twist_base、twist_target 作统一行缩放与转置，除以非零 G 和行单位之积。absorb 将权重并入一槽。主定理下界依 trim、run、scalar_lower 先删零项，r=h 时保留两个标号端点和一次高度。

**原工程**　[`Products.glynn`](../lean4_exit1/PermExit1/Products.lean#L294)（标量） · [`Products.glynn_upper`](../lean4_exit1/PermExit1/Products.lean#L308)（标量） · [`F4Transform.twist_base`](../lean4_exit1/PermExit1/F4Transform.lean#L43)（标量、覆盖） · [`F4Transform.twist_target`](../lean4_exit1/PermExit1/F4Transform.lean#L49)（标量） · [`F4Weight.weight`](../lean4_exit1/PermExit1/F4Weight.lean#L14)（标量） · [`Products.glynn_word`](../lean4_exit1/PermExit1/Products.lean#L267)（标量、覆盖、四阶） · [`Products.glynn_sum`](../lean4_exit1/PermExit1/Products.lean#L274)（标量、覆盖、四阶）

**补充证明**　[`SCFrame.signed_expansion`](SCFrame.lean#L13)（独立） · [`PConclusions.absorb`](PConclusions.lean#L18)（标量） · [`PScalarLower.scalar_lower`](PScalarLower.lean#L27)（标量） · [`PShort.trim`](PShort.lean#L16)（标量） · [`PScalarLower.run`](PScalarLower.lean#L15)（标量）

## 引理 59　A common row basis

[英文原文 4980-4991](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4980) · [证明 4993-5051](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L4993) · 本次核对为**已核对**

**前提与范围**　n≥3，Full、Same 和 Z₁(E)=V 仅限 E。Same 比较 QF_i 的真核，Paper1.same_iff 只在 Full 下等同于比较 φ 的核。

**推导**　local_alignment 避免对子族外槽位附加非零假设。active_exists、row_iso、row_match 和 compare_read 依次取得活动行、同构、双基平方匹配与二次读数一致。Paper1.common_row 由 Alignment.vary 和平移参数证明任意参照项均有非零比较并得到单项式基。各行按列系数与 Kⁿ 识别。对齐后相等的是带槽标号的二次读数，不要求不同父项的物理输出相等。

**原工程**　[`F4Frame.row_basis`](../lean4_exit1/PermExit1/F4Frame.lean#L75)（标量、覆盖） · [`F4Frame.row_match`](../lean4_exit1/PermExit1/F4Frame.lean#L95)（标量、覆盖） · [`F4Dual.rowDual`](../lean4_exit1/PermExit1/F4Dual.lean#L126)（标量、覆盖） · [`F4Compare.vary`](../lean4_exit1/PermExit1/F4Compare.lean#L115)（标量、覆盖） · [`F4Axis.active_exists`](../lean4_exit1/PermExit1/F4Axis.lean#L55)（标量、覆盖） · [`F4Frame.row_iso`](../lean4_exit1/PermExit1/F4Frame.lean#L56)（标量、覆盖） · [`F4Dual.compare_read`](../lean4_exit1/PermExit1/F4Dual.lean#L28)（标量、覆盖）

**补充证明**　[`SCFrame.same_iff`](SCFrame.lean#L33)（独立） · [`SCFrame.common_row`](SCFrame.lean#L74)（独立）

## 引理 60　Reference parent on the current row

[英文原文 5053-5055](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5053) · [证明 5057-5084](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5057) · 本次核对为**已核对**

**前提与范围**　沿用引理 59 的局部假设，参考项固定，当前行异于活动行，存在非零比较参数。原库的 linesD 和 uniqueSlots 另有全局非零前提 nz。补充包的 line_local 与 recover_slots 不要求子族外非零。

**推导**　reference 以第三坐标消去非对角项，由 γ_b+γ_c=−t 得 2γ_b=−t，再得 t′(t′−t)=0。Alignment.row_sign 与 Alignment.lines 统一首行符号，全部槽的符号乘积 εⁿ 计入整项单位。Paper1.line_local 无须子族外非零条件。line_iff 对任意子族 E 恢复纯乘积形式。

**原工程**　[`F4Matrix.reference`](../lean4_exit1/PermExit1/F4Matrix.lean#L103)（标量、覆盖） · [`F4Lines.Alignment.row_sign`](../lean4_exit1/PermExit1/F4Lines.lean#L15)（标量、覆盖） · [`F4Lines.linesD`](../lean4_exit1/PermExit1/F4Lines.lean#L72)（标量、覆盖） · [`F4Core.uniqueSlots`](../lean4_exit1/PermExit1/F4Core.lean#L133)（独立）

**补充证明**　[`SCFrame.line_local`](SCFrame.lean#L104)（独立） · [`RProduct.line_iff`](RProduct.lean#L61)（独立） · [`RProduct.recover_slots`](RProduct.lean#L29)（联合）

## 引理 61　Vanishing increments

[英文原文 5184-5190](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5184) · [证明 5191-5239](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5191) · 本次核对为**分步推出**

**前提与范围**　标量等号展开 m=G，达到标量下界和相应划分的共同规模条件。初始允许所有类别，权重与各槽非零、各产品独立由最短性推出。

**推导**　shortest、support、run_of_equality 和 of_marked 依严格尾界先排除 V，继而 P₀=0 排除 X 并使总增益与 A* 消失。放松式给 q_h=0，回到未放松高度排除 S₀。Vanishes、afterVanishing 给出 R_p(D)=0、高位 v=C 及低位 v=b_h=0。中央配对使用引理 53。

**补充证明**　[`PDirect.Vanishes`](PDirect.lean#L19)（标量） · [`PDirect.of_marked`](PDirect.lean#L45)（标量） · [`PScalarLower.run_of_equality`](PScalarLower.lean#L42)（标量） · [`PDirectOrder.afterVanishing`](PDirectOrder.lean#L90)（标量） · [`PScalarLower.shortest`](PScalarLower.lean#L36)（标量） · [`PScalarOrder.support`](PScalarOrder.lean#L73)（标量） · [`PScalarOrder.irredundant_of_shortest`](PScalarOrder.lean#L56)（标量）

## 引理 62　Simultaneous isolation

[英文原文 5248-5255](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5248) · [证明 5256-5289](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5256) · 本次核对为**分步推出**

**前提与范围**　沿用等号顺序。对每个高位 i 和低位 k，存在同一 t_ik 适用于所有 l=n−p 元集合及所有满足隔离要求的提升，允许 t_ik=0。

**推导**　max_read、assign_high 和 W.isolate 由 v=C、内根为零依次校正高位读数，取 A 的补集坐标。low_h、low_pass 先处理 h 再降至 h−1。scale_slice、compare_slices、exchange、W.transport 和 isolation 经同一次删除同时处理更换提升和相邻集合。

**原工程**　[`F4Isolate.W.isolate`](../lean4_exit1/PermExit1/F4Isolate.lean#L118)（标量） · [`F4Transport.W.transport`](../lean4_exit1/PermExit1/F4Transport.lean#L110)（标量） · [`F4Isolate.max_read`](../lean4_exit1/PermExit1/F4Isolate.lean#L40)（标量） · [`F4Isolate.assign_high`](../lean4_exit1/PermExit1/F4Isolate.lean#L65)（标量） · [`F4Low.low_h`](../lean4_exit1/PermExit1/F4Low.lean#L56)（标量） · [`F4Low.low_pass`](../lean4_exit1/PermExit1/F4Low.lean#L77)（标量） · [`F4Transport.scale_slice`](../lean4_exit1/PermExit1/F4Transport.lean#L25)（标量） · [`F4Transport.compare_slices`](../lean4_exit1/PermExit1/F4Transport.lean#L57)（标量） · [`F4Transport.exchange`](../lean4_exit1/PermExit1/F4Transport.lean#L84)（标量）

**补充证明**　[`PScalarLower.shortest`](PScalarLower.lean#L36)（标量） · [`PScalarOrder.support`](PScalarOrder.lean#L73)（标量） · [`PScalarOrder.isolation`](PScalarOrder.lean#L236)（独立）

## 引理 63　Incidence of slot lines

[英文原文 5298-5303](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5298) · [证明 5304-5344](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5304) · 本次核对为**分步推出**

**前提与范围**　沿用最短性、隔离及 l+1 个以内槽独立。仅在 t_ik 非零的反设下比较高低两项的 l 重乘积空间。

**推导**　equal_slice 得两空间相同。bottom_hits 取代数投影，unique_gain 和 descent 由 (n−d)(d+1−m)≤n−m 排除 m<d，W.hit 降至单点得到槽线置换。low_zero、noHigh 和 incidence 先迫使全部隔离比例 tᵢₖ=0，原展开系数 λₖ 仍然非零，再由原等式排除高位，将湮灭子等式下降至所有 j≤p。

**原工程**　[`F4Hit.W.hit`](../lean4_exit1/PermExit1/F4Hit.lean#L136)（标量） · [`F4Exclude.noHigh`](../lean4_exit1/PermExit1/F4Exclude.lean#L113)（标量） · [`F4Exclude.equal_slice`](../lean4_exit1/PermExit1/F4Exclude.lean#L39)（标量） · [`F4Hit.bottom_hits`](../lean4_exit1/PermExit1/F4Hit.lean#L42)（标量） · [`F4Hit.unique_gain`](../lean4_exit1/PermExit1/F4Hit.lean#L76)（标量） · [`F4Hit.descent`](../lean4_exit1/PermExit1/F4Hit.lean#L92)（标量） · [`F4Exclude.low_zero`](../lean4_exit1/PermExit1/F4Exclude.lean#L92)（标量）

**补充证明**　[`PScalarOrder.incidence`](PScalarOrder.lean#L255)（标量） · [`PDirectEquality.complete_after`](PDirectEquality.lean#L22)（标量）

## 引理 64　Equality in every order

[英文原文 5352-5357](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5352) · [证明 5358-5373](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5358) · 本次核对为**已核对**

**前提与范围**　沿用本节 n≥N_W、m=G 的标量恒等式、Ξ(M)=σ≥0 及引理 63 的张成结论。D 全部 Full，Z_j(D)=Z_j(M) 包含目标空间至 p。对 D 的每种顺序、每个位置、每条有标号源箭头逐项断言。

**推导**　W.everyArrow、arm_bound 与 strictArrow 用 0≤Ξ(M)≤Ξ(D)≤0 排除任何一处严格不等。doubleShadow、zeroSource 和 evenSource 在有 0→2 源时给 k₂=C₂，结合 full_read 得二次真核相同。依引理 59，在 Full 下，Same 对真核的比较等价于对标号核的比较。

**原工程**　[`F4Order.everyArrow`](../lean4_exit1/PermExit1/F4Order.lean#L86)（标量） · [`F4Order.evenSource`](../lean4_exit1/PermExit1/F4Order.lean#L132)（标量） · [`F3Shadow.doubleShadow`](../lean4_exit1/PermExit1/F3Shadow.lean#L77)（标量、覆盖） · [`F4Budget.arm_bound`](../lean4_exit1/PermExit1/F4Budget.lean#L81)（标量） · [`F4Shadow.strictArrow`](../lean4_exit1/PermExit1/F4Shadow.lean#L104)（标量、覆盖） · [`F4Full.full_read`](../lean4_exit1/PermExit1/F4Full.lean#L81)（标量、覆盖） · [`F4Order.WOrder`](../lean4_exit1/PermExit1/F4Order.lean#L56)（标量） · [`F4First.zeroSource`](../lean4_exit1/PermExit1/F4First.lean#L89)（标量、覆盖）

**补充证明**　[`PDirectEquality.complete_after`](PDirectEquality.lean#L22)（标量） · [`PScalarOrder.account`](PScalarOrder.lean#L149)（标量） · [`PScalarOrder.assemble`](PScalarOrder.lean#L193)（标量）

## 引理 65　Connectivity for two odd arms

[英文原文 5383-5386](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5383) · [证明 5387-5432](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5387) · 本次核对为**已核对**

**前提与范围**　沿用本节 n≥N_W、m=G 的标量恒等式、Ξ(M)=σ≥0 及引理 63 的张成结论。n≡2 mod 4，D 全部 Full，一阶读数张满且二阶包含目标。两条奇臂只取一份 1→3。

**推导**　由引理 64 在任意顺序的 1→3 箭头取得 First(D,1)。extract_blocks、oneSource 取最大直和子族 B，得 |B|=n 与 k₃(B)=k₃(D)=nC₃。invertible_edges、edge_same 和 detect_cubic 沿边传递真核。no_split、cell_center、propagate 和 oddBlocks 以二值着色、矩形对角检测证明所有颜色相同。

**原工程**　[`F4_W.oddBlocks`](../lean4_exit1/PermExit1/F4_W.lean#L18)（标量） · [`F4Connect.no_split`](../lean4_exit1/PermExit1/F4Connect.lean#L59)（标量、覆盖） · [`F4Connect.propagate`](../lean4_exit1/PermExit1/F4Connect.lean#L98)（标量、覆盖） · [`F4Subset.extract_blocks`](../lean4_exit1/PermExit1/F4Subset.lean#L110)（标量、覆盖） · [`F4_T.oneSource`](../lean4_exit1/PermExit1/F4_T.lean#L17)（标量、覆盖） · [`F4Edge.invertible_edges`](../lean4_exit1/PermExit1/F4Edge.lean#L66)（标量、覆盖） · [`F4Edge.edge_same`](../lean4_exit1/PermExit1/F4Edge.lean#L105)（标量、覆盖） · [`F4Edge.detect_cubic`](../lean4_exit1/PermExit1/F4Edge.lean#L95)（标量、覆盖） · [`F4Test.cell_center`](../lean4_exit1/PermExit1/F4Test.lean#L70)（标量、覆盖） · [`F4Order.WOrder`](../lean4_exit1/PermExit1/F4Order.lean#L56)（标量） · [`F4Order.everyArrow`](../lean4_exit1/PermExit1/F4Order.lean#L86)（标量）

**补充证明**　[`PDirectEquality.complete_after`](PDirectEquality.lean#L22)（标量） · [`PScalarOrder.account`](PScalarOrder.lean#L149)（标量） · [`PScalarOrder.assemble`](PScalarOrder.lean#L193)（标量）

## 引理 66　Exhaustion and coefficients

[英文原文 5443-5448](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5443) · [证明 5449-5511](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5449) · 本次核对为**分步推出**

**前提与范围**　已知 Line(D)、Z₂(D)=Z₂(M)、G 个有标号项独立及 Full 的精确成员测试。权重公式适用于任意允许的规范化表示，固定原产品时系数唯一。

**推导**　legal_transfer 和 line_propagation 传递同列、矩形及带 d² 的行差算子。single_support、column_slots、read_pairs、sign_vector 恢复逐槽单位和符号，line_full 与 axis 得 D=M。complete_after、select_base、weight 和 coordinates 用隔离点评值确定权重，equality、independent_weights 给出完整性和唯一性。

**原工程**　[`F4_W.axis`](../lean4_exit1/PermExit1/F4_W.lean#L29)（标量） · [`F4All.legal_transfer`](../lean4_exit1/PermExit1/F4All.lean#L18)（标量、覆盖） · [`F4All.line_propagation`](../lean4_exit1/PermExit1/F4All.lean#L67)（标量、覆盖） · [`F4Column.single_support`](../lean4_exit1/PermExit1/F4Column.lean#L75)（标量、覆盖） · [`F4Column.column_slots`](../lean4_exit1/PermExit1/F4Column.lean#L104)（标量、覆盖） · [`F4Recover.read_pairs`](../lean4_exit1/PermExit1/F4Recover.lean#L70)（标量、覆盖） · [`F4Recover.sign_vector`](../lean4_exit1/PermExit1/F4Recover.lean#L86)（标量、覆盖） · [`F4Exhaust.line_full`](../lean4_exit1/PermExit1/F4Exhaust.lean#L34)（标量） · [`F4Transform.select_base`](../lean4_exit1/PermExit1/F4Transform.lean#L71)（标量、覆盖） · [`F4Weight.weight`](../lean4_exit1/PermExit1/F4Weight.lean#L14)（标量） · [`F4_W.lines`](../lean4_exit1/PermExit1/F4_W.lean#L47)（标量）

**补充证明**　[`PDirectEquality.complete_after`](PDirectEquality.lean#L22)（标量） · [`PDirectEquality.coordinates`](PDirectEquality.lean#L63)（标量） · [`PDirectEquality.equality`](PDirectEquality.lean#L90)（标量） · [`PAligned.independent_weights`](PAligned.lean#L23)（标量） · [`RProduct.weighted_iff`](RProduct.lean#L80)（联合）

## 引理 67　Recovery

[英文原文 5552-5576](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5552) · [证明 5577-5598](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5577) · 本次核对为**分步推出**

**前提与范围**　固定一套提升，n≥3。普通域 0≤j≤n，Euler 恢复须 j<n。标记输入只用 1≤j≤n。度零非空判据在已删零的族上成立。

**推导**　chooseLift、deleteZeroT 保持原有方向。recoverOrd21 和 recoverTag21 分别给梯度恢复与求和恢复，并验证总族剩余秩为零。zeroContactT 及两个一次核引理处理边界。Adjoin.invisible 检验额外 X₁₁ⁿ 的反差。

**原工程**　[`EvalBase.chooseLift`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L328)（覆盖） · [`EvalBase.recoverOrd21`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L1102)（覆盖） · [`EvalBase.recoverTag21`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L1143)（覆盖） · [`EvalBase.deleteZeroT`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L368)（覆盖） · [`EvalBase.kRank_ord_deg0_eq_zero`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L854)（覆盖） · [`EvalBase.kRank_ord_deg1_eq_zero`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L1031)（覆盖） · [`EvalBase.kRank_marked_deg1_eq_zero`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L1042)（覆盖） · [`EvalBase.zeroContactT`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L870)（覆盖）

**补充证明**　[`SDAdjoin.invisible`](SDAdjoin.lean#L26)（独立）

## 引理 68　Descent and exchange of types

[英文原文 5604-5611](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5604) · [证明 5612-5665](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5612) · 本次核对为**已核对**

**前提与范围**　按 §16 开头的约定删去零乘积，zeroSplitT 使用剩余各项非零的前提。固定同一子集和连续有效层。两类互换对 1≤j<n 有效，另有普通 j=0，普通顶层没有恢复断言。

**推导**　contactImage 拉回交，deleteBoards 用上下层主坐标双计数，得 j²cⱼ≤(n−j+1)²cⱼ₋₁。普通输入可下到 0，标记输入只下到 1。cRank_descent 与 RRank_ascent 归一化，cross22 和 zeroSplitT 分开正次数与零次。ordinary_top 给重复格真实覆盖与顶层零接触。

**原工程**　[`UpstreamHooks.cRank_descent`](../lean4_exit1/PermExit1P3C/UpstreamHooks.lean#L590)（标量、覆盖） · [`UpstreamHooks.RRank_ascent`](../lean4_exit1/PermExit1P3C/UpstreamHooks.lean#L639)（覆盖） · [`EvalBase.cross22`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L1253)（覆盖） · [`EvalBase.zeroSplitT`](../lean4_exit1/PermExit1P3C/EvalBase.lean#L1415)（覆盖） · [`RunAndGrowth.marked_contact`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L1924)（覆盖） · [`F3Delete.deleteStep`](../lean4_exit1/PermExit1/F3Delete.lean#L87)（标量、覆盖） · [`F3Delete.deleteBoards`](../lean4_exit1/PermExit1/F3Delete.lean#L64)（标量、覆盖） · [`F3Delete.upperDelete`](../lean4_exit1/PermExit1/F3Delete.lean#L40)（标量、覆盖） · [`F3Delete.contactImage`](../lean4_exit1/PermExit1/F3Delete.lean#L136)（标量、覆盖）

**补充证明**　[`PRepeated.grid`](PRepeated.lean#L108)（独立） · [`PRepeatedTop.ordinary_top`](PRepeatedTop.lean#L91)（独立）

## 例 6　Why the endpoints move when \(4\mid n\)

[英文原文 5673-5679](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5673) · 本次核对为**吻合**

**前提与范围**　n=8 的算术示例不使用大阶下界。普遍的中点障碍假设 n≥4 且 4∣n。

**推导**　endpoints_eight 检查两张源表 {1}、{1,3} 和共同端点维数 56，得到 128。even_midpoint_invalid 验偶中点会引入零层，实际标记臂排除了该层。

**补充证明**　[`PExamples.endpoints_eight`](PExamples.lean#L88)（独立） · [`PExamples.even_midpoint_invalid`](PExamples.lean#L96)（独立）

## 引理 69　One height

[英文原文 5719-5733](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5719) · [证明 5734-5756](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5734) · 本次核对为**分步推出**

**前提与范围**　给定非零族及同一提升，两端互补。任取子集 X，不要求宽度或排序条件，重合端点只计一次高度。

**推导**　unweightedPairOn_eval 与 cross23_24 算配对、非负性和全族恒等式。central 以补集限制配对推出任意 X 的局部不等式，central_of_cover 将该命题接到真实覆盖。

**原工程**　[`RunAndGrowth.unweightedPairOn_eval`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L853)（覆盖） · [`RunAndGrowth.cross23_24`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L882)（覆盖）

**补充证明**　[`PCentral.central_of_cover`](PCentral.lean#L205)（独立）

## 引理 70　Two complete inverse images

[英文原文 5811-5813](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5811) · [证明 5818-5926](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5818) · 本次核对为**分步推出**

**前提与范围**　同一分组及前驱，父项在 H 内。入口按两臂分别对齐，同阶也保留两项。B≥n^(−1/8) 进入粗分支，其余含 B=0 进入细分支。

**推导**　step 分别用内外根完整逆像，positionT 望远镜化得入口损失和两根平均，逐臂每项 ≤100n²P。gaps25 加总得 200n² 和 exp(−8√n) 界。

**原工程**　[`RunAndGrowth.positionT`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L1257)（覆盖） · [`RunAndGrowth.gaps25`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L2727)（覆盖） · [`MergeStep.step`](../lean4_exit1/PermExit1/MergeStep.lean#L24)（覆盖） · [`MergeMark.hooks`](../lean4_exit1/PermExit1/MergeMark.lean#L105)（覆盖）

## 引理 71　Ordered projection

[英文原文 5939-5955](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5939) · [证明 5956-5976](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5956) · 本次核对为**分步推出**

**前提与范围**　固定臂，严格 v>C_p/2 才为高位，E 的定义域先消掉 D₁。ν 取真实商，投影的像是实际可读像的全原像。

**推导**　highProjectionT 在原排序构造投影和提升，算高坐标联合秩、投影核及误差。先投影到所有高位，再按原序消低位，最后为 q。放宽还用 Jstar_le_pow4 和 C_p≤d。

**原工程**　[`RunAndGrowth.highProjectionT`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L2232)（覆盖） · [`RunAndGrowth.gaps25`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L2727)（覆盖） · [`Core.Jstar_le_pow4`](../lean4_exit1/PermExit1P3C/Core.lean#L1201)（标量、覆盖） · [`MergeHigh.error_le`](../lean4_exit1/PermExit1/MergeHigh.lean#L160)（标量、覆盖）

## 例 7　Interleaved high and low positions

[英文原文 5978-6009](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L5978) · 本次核对为**分步推出**

**前提与范围**　n=10 的实物前六项，按零起行优先编号，三阶输入。高低分类和核维数针对这一前缀的指定投影。

**推导**　cancel 与 extension 允许接重复格覆盖。measured 验两列增量及先看高位时的 120、116、120。joint_rank 得 356，kernel_four 与 exists_projection 给 360−356=4。前缀逐项的 10 不能代替核维数。

**补充证明**　[`PTen.product`](PTen.lean#L55)（独立） · [`PTen.zero_iff`](PTen.lean#L66)（独立） · [`PTenRead.tuple_rank`](PTenRead.lean#L71)（独立） · [`PSix.marked_tuple`](PSix.lean#L42)（独立） · [`PSix.cancel`](PSix.lean#L61)（独立） · [`PSix.extension`](PSix.lean#L66)（独立） · [`PSix.measured`](PSix.lean#L70)（独立） · [`PInterleave.order_loss`](PInterleave.lean#L68)（独立） · [`PTripleRank.joint_rank`](PTripleRank.lean#L108)（独立） · [`PTripleRank.kernel_four`](PTripleRank.lean#L114)（独立） · [`PTripleRank.exists_projection`](PTripleRank.lean#L124)（独立）

## 引理 72　Physical labels

[英文原文 6016-6026](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6016) · [证明 6033-6067](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6033) · 本次核对为**分步推出**

**前提与范围**　高位的非满父项、槽非零、p≥5、p+5≤n。强见证判据是 dim Φ_ip>.99C_p，适用于所有核方向及物理二次式。

**推导**　先从二次像下降并延拓，再统一验证所有三次关系。markDescend 给导数误差包含。physical_labels 与 labels_for_run 保留整像判据，后续合并可在增量不足时丢弃见证。

**原工程**　[`F3Witness.witness`](../lean4_exit1/PermExit1/F3Witness.lean#L50)（标量、覆盖） · [`F3Mark.markDescend`](../lean4_exit1/PermExit1/F3Mark.lean#L94)（标量、覆盖） · [`MergeMark.witnesses`](../lean4_exit1/PermExit1/MergeMark.lean#L27)（标量、覆盖） · [`MergeHigh.error_le`](../lean4_exit1/PermExit1/MergeHigh.lean#L160)（标量、覆盖）

**补充证明**　[`PLabels.physical_labels`](PLabels.lean#L36)（独立） · [`PLabels.projected_labels`](PLabels.lean#L83)（独立） · [`PLabels.labels_for_run`](PLabels.lean#L112)（独立）

## 引理 73　One board and successive quotients

[英文原文 6069-6071](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6069) · [证明 6079-6166](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6079) · 本次核对为**分步推出**

**前提与范围**　同一投影、同一前驱和同一块子板。按 v>.99C_p 使用见证，因 v≤H≤dim Φ 可以调用引理 72。

**推导**　boardBound 与 jointBound 在实际商中计算。target_split、kernel_identity 和 exact_quotient 验 S†、核与余维等式。witnessSave 及 priorSave 在同一核中取较大节省，再由 rankKept、mark 和 gaps25 推出两道剩余秩界。先恢复 Y′，再选单板测试。各高位的 v−b 是非负接触增量，交错时仅对高位求和仍不超过整个前缀后的剩余秩。

**原工程**　[`MergeTri.witnessSave`](../lean4_exit1/PermExit1/MergeTri.lean#L122)（标量、覆盖） · [`MergeTri.priorSave`](../lean4_exit1/PermExit1/MergeTri.lean#L143)（标量、覆盖） · [`MergeTri.rankKept`](../lean4_exit1/PermExit1/MergeTri.lean#L180)（标量、覆盖） · [`MergeJoint.boardBound`](../lean4_exit1/PermExit1/MergeJoint.lean#L133)（标量、覆盖） · [`MergeJoint.jointBound`](../lean4_exit1/PermExit1/MergeJoint.lean#L63)（标量、覆盖） · [`MergeMark.mark`](../lean4_exit1/PermExit1/MergeMark.lean#L52)（标量、覆盖） · [`RunAndGrowth.gaps25`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L2727)（覆盖） · [`F3Pivots.boardAverage`](../lean4_exit1/PermExit1/F3Pivots.lean#L145)（标量、覆盖） · [`F3Pivots.boardPivots`](../lean4_exit1/PermExit1/F3Pivots.lean#L85)（标量、覆盖） · [`F3Pivots.boardDetect`](../lean4_exit1/PermExit1/F3Pivots.lean#L112)（标量、覆盖）

**补充证明**　[`SDQuotient.target_split`](SDQuotient.lean#L23)（独立） · [`SDQuotient.kernel_identity`](SDQuotient.lean#L39)（独立） · [`SDQuotient.exact_quotient`](SDQuotient.lean#L70)（独立）

## 引理 74　The early and late ranges

[英文原文 6199-6205](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6199) · [证明 6206-6227](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6206) · 本次核对为**吻合**

**前提与范围**　两条臂用各自对齐的切点。D_early 只对 D 的诱导次序求和，D_start 在全序读 H 的入口差。

**推导**　telescope26 先在孤立 D 上求早段，再在 X 之后求晚段。Xi_D1_bound 保留 X 的端点扣除、βR/d 和负的 D_early。early27 之后才合并 H。

**原工程**　[`Assembly.Xi_D1_bound`](../lean4_exit1/PermExit1P3C/Assembly.lean#L610)（覆盖） · [`Assembly.early27`](../lean4_exit1/PermExit1P3C/Assembly.lean#L1222)（覆盖） · [`Assembly.telescope26`](../lean4_exit1/PermExit1P3C/Assembly.lean#L457)（覆盖）

## 引理 75　Length inequality

[英文原文 6229-6238](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6229) · [证明 6245-6331](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6245) · 本次核对为**分步推出**

**前提与范围**　固定同一次覆盖和顺序，充分大 n。五类为 X、D、H、S₀、V。κ 是 V 的末端核增量。

**推导**　CrossEntropy 与 early27 控制 β 和 η。窄带收 S₀，尾部按互换后固定集合下降。budget28 中 D_early、D_start、E_tr/2、|S₀|/2、|V|/4 及两臂 κ 只计一次。再用 lowerT 排除等号时删项。

**原工程**　[`Assembly.budget28`](../lean4_exit1/PermExit1P3C/Assembly.lean#L1824)（覆盖） · [`Assembly.lowerT`](../lean4_exit1/PermExit1P3C/Assembly.lean#L3003)（覆盖） · [`MergeMark.hooks`](../lean4_exit1/PermExit1/MergeMark.lean#L105)（覆盖） · [`NumericT.CrossEntropy`](../lean4_exit1/PermExit1P3C/NumericT.lean#L680)（覆盖） · [`NumericT.mkCrossEntropy`](../lean4_exit1/PermExit1P3C/NumericT.lean#L1275)（覆盖） · [`NumericT.eventually_CrossEntropy`](../lean4_exit1/PermExit1P3C/NumericT.lean#L1729)（覆盖） · [`Assembly.early27`](../lean4_exit1/PermExit1P3C/Assembly.lean#L1222)（覆盖）

## 引理 76　Equality data

[英文原文 6347-6353](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6347) · [证明 6354-6369](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6354) · 本次核对为**分步推出**

**前提与范围**　m=G，在任意实际运行的同一 D、H 上。First 涵盖 D 的每个排列，不能只对某一个排序取等。

**推导**　equality_data 显式给出 D 恰为 Full 类、D 与 H 不交且并为全族、三个空类和三项消失。用 gaps25、重排 D 的独立运行和 D_start 归零，分别得普通剩余为零、First 和入口秩相等。

**原工程**　[`Assembly.budget28`](../lean4_exit1/PermExit1P3C/Assembly.lean#L1824)（覆盖） · [`Assembly.handoffT`](../lean4_exit1/PermExit1P3C/Assembly.lean#L3076)（覆盖） · [`MergeUnweighted.covered`](../lean4_exit1/PermExit1/MergeUnweighted.lean#L40)（覆盖） · [`RunAndGrowth.gaps25`](../lean4_exit1/PermExit1P3C/RunAndGrowth.lean#L2727)（覆盖）

**补充证明**　[`SDEquality.equality_data`](SDEquality.lean#L16)（独立）

## 引理 77　Transfer of blocks

[英文原文 6371-6382](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6371) · [证明 6389-6415](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6389) · 本次核对为**分步推出**

**前提与范围**　Full(E) 与所有顺序的 First(E,j)，1≤j≤n−2。任意极大直和子族，两个输入域分别是全部算子与目标湮灭子。

**推导**　readings_both 验两域各自的满读数与核，transfer_of_blocks 给非零边双射、真实二次核相同及连通分量直和。反向包含由满性给等余维，component_same 沿边传播。

**原工程**　[`F4Subset.extract_blocks`](../lean4_exit1/PermExit1/F4Subset.lean#L110)（标量、覆盖） · [`F4Edge.invertible_edges`](../lean4_exit1/PermExit1/F4Edge.lean#L66)（标量、覆盖） · [`F4Edge.edge_same`](../lean4_exit1/PermExit1/F4Edge.lean#L105)（标量、覆盖） · [`F4_T.oneSource`](../lean4_exit1/PermExit1/F4_T.lean#L17)（标量、覆盖） · [`F4Connect.block_decomp`](../lean4_exit1/PermExit1/F4Connect.lean#L22)（标量、覆盖）

**补充证明**　[`PBlocksRead.readings_both`](PBlocksRead.lean#L95)（独立） · [`PBlocks.transfer_of_blocks`](PBlocks.lean#L130)（独立） · [`PBlocks.component_same`](PBlocks.lean#L147)（独立）

## 引理 78　Integrability of component projections

[英文原文 6417-6425](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6417) · [证明 6431-6471](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6431) · 本次核对为**分步推出**

**前提与范围**　有限分组，1≤j≤n−2，j 层组间直和，j 与 j+1 层都含目标。只有最后推广到第一导数时才要求原族有覆盖。

**推导**　project_scalar 通过伴随与上层包含给闭合性。prolong_d 与 quad_lift 用欧拉公式维持闭合和二次消灭，integrate 降至输入度零。integrable_cover 和 active_covers 在同一唯一组上给出覆盖。

**原工程**　[`F4Integral.integrate`](../lean4_exit1/PermExit1/F4Integral.lean#L82)（独立） · [`F4Project.project_sum`](../lean4_exit1/PermExit1/F4Project.lean#L114)（独立） · [`F4Project.integrable`](../lean4_exit1/PermExit1/F4Project.lean#L149)（独立） · [`F4Project.project_scalar`](../lean4_exit1/PermExit1/F4Project.lean#L66)（独立） · [`F4Integral.prolong_d`](../lean4_exit1/PermExit1/F4Integral.lean#L21)（独立） · [`F4Integral.quad_lift`](../lean4_exit1/PermExit1/F4Integral.lean#L44)（独立）

**补充证明**　[`PIntegrable.active_covers`](PIntegrable.lean#L70)（独立） · [`PIntegrable.integrable_cover`](PIntegrable.lean#L120)（独立）

## 引理 79　Parity alternatives

[英文原文 6473-6477](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6473) · [证明 6478-6503](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6478) · 本次核对为**分步推出**

**前提与范围**　删零族、Full(D)、2≤p₀=ℓ₀−2≤n−2，普通满接触和首步等号，不使用入口等号。

**推导**　commonKernel 在偶端点调用 zeroSource。奇端点由 oneSource 构造 n 个块，用 no_split 和 cell_center 在二着色中逐格测试，propagate 传递核相等。

**原工程**　[`F4_T.commonKernel`](../lean4_exit1/PermExit1/F4_T.lean#L32)（覆盖） · [`F3Shadow.doubleShadow`](../lean4_exit1/PermExit1/F3Shadow.lean#L77)（标量、覆盖） · [`F4Ranks.contact`](../lean4_exit1/PermExit1/F4Ranks.lean#L106)（覆盖） · [`F4Connect.no_split`](../lean4_exit1/PermExit1/F4Connect.lean#L59)（标量、覆盖） · [`F4Connect.propagate`](../lean4_exit1/PermExit1/F4Connect.lean#L98)（标量、覆盖） · [`F4Test.cell_center`](../lean4_exit1/PermExit1/F4Test.lean#L70)（标量、覆盖） · [`F4_T.oneSource`](../lean4_exit1/PermExit1/F4_T.lean#L17)（标量、覆盖）

## 引理 80　Propagation to the whole family

[英文原文 6512-6514](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6512) · [证明 6515-6565](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6515) · 本次核对为**分步推出**

**前提与范围**　给定大阶的等长一阶覆盖，普通入口 2≤s₀≤p₀<n。要传递全部二次湮灭关系，包括 J 之外者。

**推导**　allLines 先下降再用入口秩相等。legal_transfer 以同一 d 传递三组方程。single_support 排除同列占用，sign_vector 保留行单位恢复符号。complete 用同一 n 的短覆盖不可能性排除重复符号。

**原工程**　[`F4All.allLines`](../lean4_exit1/PermExit1/F4All.lean#L94)（覆盖） · [`F4Complete.complete`](../lean4_exit1/PermExit1/F4Complete.lean#L45)（覆盖） · [`MergeUnweighted.covered`](../lean4_exit1/PermExit1/MergeUnweighted.lean#L40)（覆盖） · [`F4All.legal_transfer`](../lean4_exit1/PermExit1/F4All.lean#L18)（标量、覆盖） · [`F4Recover.sign_vector`](../lean4_exit1/PermExit1/F4Recover.lean#L86)（标量、覆盖） · [`F4Column.single_support`](../lean4_exit1/PermExit1/F4Column.lean#L75)（标量、覆盖）

## 引理 81　Diagonal actions

[英文原文 6577-6583](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6577) · [证明 6584-6598](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6584) · 本次核对为**分步推出**

**前提与范围**　n≥3，特征零，符号族完整。行恒等式在归一化坐标下对所有行势 u 成立。构造关系才限制 ∑u=0。外直和取实际对角作用像，原族各项可独立乘单位。

**推导**　rowAct_at、row_inj、param 识别每个 Y 的零和行参数。row_relation 将行作用用于 Glynn 公式。witness_inj 和 embed_inj 依次给下界及核包含。diagonal_lower 由 normalFrame 传回原族，得各项维数 n−1 和 n−1≤δ≤Δ。依赖图排除了 upper、dimensions、torus 和 tangent。

**原工程**　[`F4Images.ker_sumY`](../lean4_exit1/PermExit1/F4Images.lean#L105)（独立） · [`F4_Chi.witness_inj`](../lean4_exit1/PermExit1/F4_Chi.lean#L46)（覆盖） · [`F4_Chi.embed_inj`](../lean4_exit1/PermExit1/F4_Chi.lean#L32)（覆盖） · [`F4Row.param`](../lean4_exit1/PermExit1/F4Row.lean#L96)（覆盖） · [`F4Row.row_relation`](../lean4_exit1/PermExit1/F4Row.lean#L107)（覆盖） · [`F4Normalize.normalFrame`](../lean4_exit1/PermExit1/F4Normalize.lean#L42)（覆盖） · [`F4_Chi.dim_zeroSum`](../lean4_exit1/PermExit1/F4_Chi.lean#L16)（覆盖） · [`F4Row.rowAct_at`](../lean4_exit1/PermExit1/F4Row.lean#L70)（覆盖） · [`F4Row.row_inj`](../lean4_exit1/PermExit1/F4Row.lean#L81)（覆盖）

**补充证明**　[`LDiagonal.diagonal_lower`](LDiagonal.lean#L16)（独立）

## 引理 82　Tangent relations

[英文原文 6600-6604](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6600) · [证明 6610-6675](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6610) · 本次核对为**已核对**

**前提与范围**　n≥3 的完整族。规范式的替换允许使用全部单元，第一行限制只作用于各自列。权 γ_s 只用于换坐标。

**推导**　normalized_exists、normalized_unique 给出式 (49)。pair_constant、off_zero、gap_const 和 gap_column 作双列读数。rigidity 确定共同行势，probe 与 upper 给切核上界，结合对角关系下界及 normalFrame 回到原族。all_relations 给出两类实际关系之间的自然双射。tangent_dimensions 依次使用 diagonal_lower、独立的 upper、all_relations 与 joint 的秩零化度等式，给出 Δ=δ=n−1、包含双射和联合像维数 (G−1)(n−1)。

**原工程**　[`F4_Chi.tangent`](../lean4_exit1/PermExit1/F4_Chi.lean#L142)（覆盖） · [`F4Images.ker_sumT`](../lean4_exit1/PermExit1/F4Images.lean#L99)（覆盖） · [`F4Images.ker_sumY`](../lean4_exit1/PermExit1/F4Images.lean#L105)（独立） · [`F4_Chi.witness_inj`](../lean4_exit1/PermExit1/F4_Chi.lean#L46)（覆盖） · [`F4_Chi.embed_inj`](../lean4_exit1/PermExit1/F4_Chi.lean#L32)（覆盖） · [`F4_Chi.dimensions`](../lean4_exit1/PermExit1/F4_Chi.lean#L97)（覆盖） · [`F4_Chi.upper`](../lean4_exit1/PermExit1/F4_Chi.lean#L68)（覆盖） · [`F4_Chi.probe`](../lean4_exit1/PermExit1/F4_Chi.lean#L52)（覆盖） · [`F4Normalize.normalFrame`](../lean4_exit1/PermExit1/F4Normalize.lean#L42)（覆盖） · [`F4Common.gap_column`](../lean4_exit1/PermExit1/F4Common.lean#L60)（覆盖） · [`F4Common.gap_const`](../lean4_exit1/PermExit1/F4Common.lean#L37)（覆盖） · [`F4Pair.pair_constant`](../lean4_exit1/PermExit1/F4Pair.lean#L80)（覆盖） · [`F4Off.off_zero`](../lean4_exit1/PermExit1/F4Off.lean#L41)（覆盖） · [`F4Coords.rigidity`](../lean4_exit1/PermExit1/F4Coords.lean#L51)（覆盖） · [`F4_Chi.torus`](../lean4_exit1/PermExit1/F4_Chi.lean#L123)（覆盖） · [`F4_Chi.joint`](../lean4_exit1/PermExit1/F4_Chi.lean#L109)（覆盖）

**补充证明**　[`SDTangent.normalized_exists`](SDTangent.lean#L71)（独立） · [`SDTangent.normalized_unique`](SDTangent.lean#L32)（独立） · [`RProduct.all_relations`](RProduct.lean#L104)（联合） · [`LDiagonal.diagonal_lower`](LDiagonal.lean#L16)（独立） · [`LDiagonal.tangent_dimensions`](LDiagonal.lean#L29)（独立）

## 第 17 节第 (4) 项　Minimum size of a second-derivative cover at order four

[英文原文 6789-6818](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L6789) · 本次核对为**已核对**

**前提与范围**　任意特征零域，n=4，m 个任意四槽乘积，可混合、重复、相关或含零槽。所有有序坐标对包括重复坐标。目标是二阶导空间包含。

**推导**　second_eq 先把有序坐标对写为二次符号，再对符号 q 用 2q=∑ξ_g∂q/∂ξ_g。这里求导对象是算子符号，作用对象才是四次多项式。upper_by_deletion 删一个符号。perm_four_dim=36，单项至多六维。saturation_each 强迫每项导数像等于二槽子积空间，saturation 取非零子积，其一阶秩≤2 与 perm_four_rank≥4 矛盾。exact_seven_raw 以 IsLeast 合并上下界。

**补充证明**　[`PBoard.second_eq`](PBoard.lean#L30)（四阶） · [`PBoard.perm_four_dim`](PBoard.lean#L60)（四阶） · [`PBoard.perm_four_rank`](PBoard.lean#L79)（四阶） · [`PProducts.term_second_le`](PProducts.lean#L33)（四阶） · [`PProducts.pairSpan_bound`](PProducts.lean#L46)（四阶） · [`PProducts.saturation_each`](PProducts.lean#L70)（四阶） · [`PProducts.saturation`](PProducts.lean#L97)（四阶） · [`PExact.lower`](PExact.lean#L14)（四阶） · [`PDeletion.upper_by_deletion`](PDeletion.lean#L163)（四阶） · [`PExact.exact_seven`](PExact.lean#L22)（四阶） · [`PExact.exact_seven_raw`](PExact.lean#L31)（四阶） · [`PUpper.upper`](PUpper.lean#L80)（独立） · [`PCore.D2`](PCore.lean#L13)（四阶） · [`PCore.Cover`](PCore.lean#L16)（四阶） · [`PBoard.polar_rank`](PBoard.lean#L65)（四阶） · [`PDeletion.deletion_cover`](PDeletion.lean#L146)（四阶）

## 引理 83　Schatten Hölder and triangle inequalities

[英文原文 7082-7102](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L7082) · [证明 7104-7165](../../research/manuscripts/paper1_submit_20261223/P1_FORUM_PI_clean.tex#L7104) · 本次核对为**分步推出**

**前提与范围**　d≥1 的复方阵，矩阶 r>0。范数指数在 [1,∞]，投影自伴幂等。零投影与 l=1 单独说明。

**推导**　horn 用限制体积，powers 对正值前缀分部求和。matrix_holder、matrix_mixed 接有限和无穷端点。diagonal_lp 用左右读数和 Bessel，bounds 用实际总质量 W 作加权幂估计，zeroProjection 验零投影。

**原工程**　[`PairHolder.pairHolder`](../lean4_exit1/PermExit1P1/PairHolder.lean#L42)（标量、覆盖） · [`FourthMass.oneHolder`](../lean4_exit1/PermExit1P1/FourthMass.lean#L34)（标量、覆盖） · [`ProjectionOp.projectedOperator`](../lean4_exit1/PermExit1P1/ProjectionOp.lean#L29)（标量、覆盖） · [`SchattenFrame.schattenDown`](../lean4_exit1/PermExit1P1/SchattenFrame.lean#L23)（标量、覆盖）

**补充证明**　[`PHorn.horn`](PHorn.lean#L45)（独立） · [`PLogMajor.powers`](PLogMajor.lean#L32)（独立） · [`PSchatten.matrix_moment`](PSchatten.lean#L28)（独立） · [`PSchatten.matrix_holder`](PSchatten.lean#L37)（独立） · [`PSchatten.matrix_mixed`](PSchatten.lean#L44)（独立） · [`PTriangle.diagonal_lp`](PTriangle.lean#L41)（独立） · [`PSchatten.matrix_triangle`](PSchatten.lean#L55)（独立） · [`PProjected.bounds`](PProjected.lean#L40)（独立） · [`PProjected.zeroProjection`](PProjected.lean#L78)（独立）
