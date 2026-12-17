# Lean 4.36.0 定理签名

以下为导入 `PermR107Core` 后逐条执行 `#check @全名` 的输出。保留隐参数、类型类参数和命题前提。每个标题链接到定义行，公式对应关系见 [SUMMARY.md](SUMMARY.md)。

## BudgetArms

<a id="t001"></a>
### [arm_step](PermR107Core/BudgetArms.lean#L19)

§3 · 两臂与箭头的递推

```lean
PermR107Core.arm_step : ∀ (f : ℕ → ℝ) (a : ℕ), PermR107Core.arm f (a + 2) = PermR107Core.arm f a + f (a + 2)
```

<a id="t002"></a>
### [tails_step](PermR107Core/BudgetArms.lean#L26)

§3 · 两臂与箭头的递推

```lean
PermR107Core.tails_step : ∀ (p : ℕ → ℝ) (a : ℕ), PermR107Core.tails p (a + 2) = PermR107Core.tails p a + p a
```

<a id="t003"></a>
### [arm_pair](PermR107Core/BudgetArms.lean#L29)

§3 · 两臂与箭头的递推

```lean
PermR107Core.arm_pair : ∀ (f : ℕ → ℝ) (a : ℕ),
  PermR107Core.arm f a + PermR107Core.arm f (a + 1) = ∑ j ∈ Finset.range (a + 2), f j
```

<a id="t004"></a>
### [tails_pair](PermR107Core/BudgetArms.lean#L37)

§3 · 两臂与箭头的递推

```lean
PermR107Core.tails_pair : ∀ (p : ℕ → ℝ) (a : ℕ),
  PermR107Core.tails p a + PermR107Core.tails p (a + 1) = ∑ j ∈ Finset.range a, p j
```

<a id="t005"></a>
### [odd_arm_multiplicity](PermR107Core/BudgetArms.lean#L45)

§3 · (masterA) 两种奇偶计数与望远镜求和

```lean
PermR107Core.odd_arm_multiplicity : ∀ (p : ℕ → ℝ) (s : ℕ),
  PermR107Core.tails p s + PermR107Core.tails p (2 * s + 1 - s) +
      (PermR107Core.tails p (s + 1) + PermR107Core.tails p (2 * s + 1 - (s + 1))) =
    2 * ∑ j ∈ Finset.range s, p j
```

<a id="t006"></a>
### [even_arm_multiplicity](PermR107Core/BudgetArms.lean#L51)

§3 · (masterA) 两种奇偶计数与望远镜求和

```lean
PermR107Core.even_arm_multiplicity : ∀ (p : ℕ → ℝ) {s : ℕ},
  0 < s →
    PermR107Core.tails p s + PermR107Core.tails p (2 * s - s) +
        (PermR107Core.tails p (s + 1) + PermR107Core.tails p (2 * s - (s + 1))) =
      2 * ∑ j ∈ Finset.range (s - 1), p j + p (s - 1)
```

<a id="t007"></a>
### [arm_telescope](PermR107Core/BudgetArms.lean#L60)

§3 · (masterA) 两种奇偶计数与望远镜求和

```lean
PermR107Core.arm_telescope : ∀ (f W N pay : ℕ → ℝ) {a : ℕ},
  (∀ j ≤ a, 0 ≤ N j) →
    (∀ j ≤ a, f j = W j - N j) →
      (∀ (j : ℕ), j + 2 ≤ a → W j ≤ N (j + 2) + pay j) → PermR107Core.arm f a ≤ W a + PermR107Core.tails pay a
```

<a id="t008"></a>
### [arm_four_layers](PermR107Core/BudgetArms.lean#L73)

§3 · (masterA) 两种奇偶计数与望远镜求和

```lean
PermR107Core.arm_four_layers : ∀ (f : ℕ → ℝ) {s n : ℕ},
  s + 1 ≤ n →
    (∀ j ≤ n, f (n - j) = f j) →
      PermR107Core.arm f s + PermR107Core.arm f (n - s) +
          (PermR107Core.arm f (s + 1) + PermR107Core.arm f (n - (s + 1))) =
        ∑ j ∈ Finset.range (n + 1), f j + f s + f (s + 1)
```

<a id="t009"></a>
### [layerSize_pos](PermR107Core/BudgetArms.lean#L97)

§3 · (inj-pay) 与偶阶免费跨层箭头

```lean
@PermR107Core.layerSize_pos : ∀ {n j : ℕ}, j ≤ n → 0 < PermR107Core.layerSize n j
```

<a id="t010"></a>
### [injection_ceiling](PermR107Core/BudgetArms.lean#L101)

§3 · (inj-pay) 与偶阶免费跨层箭头

```lean
@PermR107Core.injection_ceiling : ∀ {n j : ℕ} {w V Y : ℕ → ℝ},
  j + 2 ≤ n →
    0 ≤ w (j + 2) →
      0 ≤ V j →
        V j ≤ Y j →
          PermR107Core.arrowPay n w V Y j ≤
            max (w j - PermR107Core.layerSize n j / PermR107Core.layerSize n (j + 2) * w (j + 2)) 0 * V j /
              PermR107Core.layerSize n j
```

<a id="t011"></a>
### [free_straddling_arrow](PermR107Core/BudgetArms.lean#L116)

§3 · (inj-pay) 与偶阶免费跨层箭头

```lean
@PermR107Core.free_straddling_arrow : ∀ {s : ℕ},
  0 < s →
    ∀ {w V Y : ℕ → ℝ},
      w (s - 1) ≤ 1 →
        w (s + 1) = 1 → 0 ≤ V (s - 1) → V (s - 1) ≤ Y (s - 1) → PermR107Core.arrowPay (2 * s) w V Y (s - 1) = 0
```

<a id="t012"></a>
### [master_weighted_budget_dimensions](PermR107Core/BudgetArms.lean#L141)

命题 1 · (masterA) 的维数形式

```lean
@PermR107Core.master_weighted_budget_dimensions : ∀ {ι : Type u_1} [inst : Fintype ι] {n s : ℕ},
  2 ≤ n →
    s = n / 2 →
      ∀ (w : ℕ → ℝ),
        (∀ j ≤ n, 0 ≤ w j ∧ w j ≤ 1) →
          (∀ j ≤ n, w (n - j) = w j) →
            w s = 1 →
              w (s + 1) = 1 →
                ∀ (V N Y E : ι → ℕ → ℝ),
                  (∀ (i : ι) (j : ℕ), 0 ≤ V i j) →
                    (∀ (i : ι) (j : ℕ), 0 ≤ N i j) →
                      (∀ j ≤ n, ∑ i, V i j - ∑ i, N i j = PermR107Core.layerSize n j ^ 2) →
                        (∀ (i : ι), ∀ j < s, Y i j ≤ N i (j + 2)) →
                          (∀ (i : ι), ∀ j < s, V i j ≤ Y i j) →
                            (∀ (e : ℕ),
                                e = s ∨ e = s + 1 →
                                  ∑ i, V i e + ∑ i, V i (n - e) ≤ PermR107Core.layerSize n e ^ 2 + ∑ i, E i e) →
                              2 ^ (n - 1) * PermR107Core.weightMass n w ≤
                                ∑ i,
                                  ((E i s / PermR107Core.layerSize n s +
                                        E i (s + 1) / PermR107Core.layerSize n (s + 1)) /
                                      2 +
                                    ∑ j ∈ Finset.range s, PermR107Core.arrowPay n w (V i) (Y i) j)
```

## BudgetPairing

<a id="t013"></a>
### [composition_rank_lower](PermR107Core/BudgetPairing.lean#L21)

命题 1 · (endprice) 限制配对与余维损失

```lean
@PermR107Core.composition_rank_lower : ∀ {K : Type u_1} {U : Type u_2} {V : Type u_3} {W : Type u_4} [inst : Field K]
  [inst_1 : AddCommGroup U] [inst_2 : Module K U] [FiniteDimensional K U] [inst_4 : AddCommGroup V]
  [inst_5 : Module K V] [FiniteDimensional K V] [inst_7 : AddCommGroup W] [inst_8 : Module K W] (f : U →ₗ[K] V)
  (g : V →ₗ[K] W),
  Module.finrank K ↥f.range + Module.finrank K ↥g.range ≤ Module.finrank K ↥(g ∘ₗ f).range + Module.finrank K V
```

<a id="t014"></a>
### [pairing_pullback_codimension](PermR107Core/BudgetPairing.lean#L43)

命题 1 · (endprice) 限制配对与余维损失

```lean
@PermR107Core.pairing_pullback_codimension : ∀ {K : Type u_1} {U : Type u_2} {V : Type u_3} {W : Type u_4}
  {T : Type u_5} [inst : Field K] [inst_1 : AddCommGroup U] [inst_2 : Module K U] [FiniteDimensional K U]
  [inst_4 : AddCommGroup V] [inst_5 : Module K V] [FiniteDimensional K V] [inst_7 : AddCommGroup W]
  [inst_8 : Module K W] [FiniteDimensional K W] [inst_10 : AddCommGroup T] [inst_11 : Module K T]
  (p : V →ₗ[K] Module.Dual K W) (l : U →ₗ[K] V) (r : T →ₗ[K] W),
  Function.Injective ⇑l →
    Function.Injective ⇑r →
      Module.finrank K U + Module.finrank K T + Module.finrank K ↥p.range ≤
        Module.finrank K V + Module.finrank K W + Module.finrank K ↥(r.dualMap ∘ₗ p ∘ₗ l).range
```

<a id="t015"></a>
### [endpoint_cost_minimal](PermR107Core/BudgetPairing.lean#L57)

命题 1 · (endprice) 限制配对与余维损失

```lean
@PermR107Core.endpoint_cost_minimal : ∀ {K : Type u_1} {U : Type u_2} {V : Type u_3} {W : Type u_4} {T : Type u_5}
  [inst : Field K] [inst_1 : AddCommGroup U] [inst_2 : Module K U] [FiniteDimensional K U] [inst_4 : AddCommGroup V]
  [inst_5 : Module K V] [FiniteDimensional K V] [inst_7 : AddCommGroup W] [inst_8 : Module K W] [FiniteDimensional K W]
  [inst_10 : AddCommGroup T] [inst_11 : Module K T] (p : V →ₗ[K] Module.Dual K W) (l : U →ₗ[K] V) (r : T →ₗ[K] W),
  Function.Injective ⇑l →
    Function.Injective ⇑r →
      Module.finrank K U + Module.finrank K T - Module.finrank K ↥(r.dualMap ∘ₗ p ∘ₗ l).range ≤
        Module.finrank K V + Module.finrank K W - Module.finrank K ↥p.range
```

<a id="t016"></a>
### [endprice](PermR107Core/BudgetPairing.lean#L66)

命题 1 · (endprice) 限制配对与余维损失

```lean
@PermR107Core.endprice : ∀ {K : Type u_1} {U : Type u_2} {V : Type u_3} {W : Type u_4} {T : Type u_5} [inst : Field K]
  [inst_1 : AddCommGroup U] [inst_2 : Module K U] [FiniteDimensional K U] [inst_4 : AddCommGroup V]
  [inst_5 : Module K V] [FiniteDimensional K V] [inst_7 : AddCommGroup W] [inst_8 : Module K W] [FiniteDimensional K W]
  [inst_10 : AddCommGroup T] [inst_11 : Module K T] (p : V →ₗ[K] Module.Dual K W) (l : U →ₗ[K] V) (r : T →ₗ[K] W),
  Function.Injective ⇑l →
    Function.Injective ⇑r →
      ∀ {C : ℕ},
        0 < C →
          Module.finrank K V = C →
            Module.finrank K W = C →
              Module.finrank K ↥p.range = C →
                ↑(Module.finrank K U + Module.finrank K T - Module.finrank K ↥(r.dualMap ∘ₗ p ∘ₗ l).range) / ↑C ≤
                  min 1 ((↑(Module.finrank K U) + ↑(Module.finrank K T)) / ↑C)
```

<a id="t017"></a>
### [sumPairing_rank](PermR107Core/BudgetPairing.lean#L99)

命题 1 · (masterA) 端点直和秩与拉回

```lean
@PermR107Core.sumPairing_rank : ∀ {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι] {V : ι → Type u_3}
  {W : ι → Type u_4} [inst_2 : (i : ι) → AddCommGroup (V i)] [inst_3 : (i : ι) → Module K (V i)]
  [∀ (i : ι), FiniteDimensional K (V i)] [inst_5 : (i : ι) → AddCommGroup (W i)] [inst_6 : (i : ι) → Module K (W i)]
  (p : (i : ι) → V i →ₗ[K] Module.Dual K (W i)),
  Module.finrank K ↥(PermR107Core.sumPairing p).range = ∑ i, Module.finrank K ↥(p i).range
```

<a id="t018"></a>
### [endpoint_from_pullback](PermR107Core/BudgetPairing.lean#L142)

命题 1 · (masterA) 端点直和秩与拉回

```lean
@PermR107Core.endpoint_from_pullback : ∀ {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι]
  {V : ι → Type u_3} {W : ι → Type u_4} [inst_2 : (i : ι) → AddCommGroup (V i)] [inst_3 : (i : ι) → Module K (V i)]
  [∀ (i : ι), FiniteDimensional K (V i)] [inst_5 : (i : ι) → AddCommGroup (W i)] [inst_6 : (i : ι) → Module K (W i)]
  [∀ (i : ι), FiniteDimensional K (W i)] {U : Type u_5} {T : Type u_6} [inst_8 : AddCommGroup U] [inst_9 : Module K U]
  [FiniteDimensional K U] [inst_11 : AddCommGroup T] [inst_12 : Module K T] [FiniteDimensional K T]
  (p : (i : ι) → V i →ₗ[K] Module.Dual K (W i)) (l : U →ₗ[K] (i : ι) → V i) (r : T →ₗ[K] (i : ι) → W i),
  Function.Injective ⇑l →
    Function.Injective ⇑r →
      ∀ {d : ℕ},
        Module.finrank K ↥(r.dualMap ∘ₗ PermR107Core.sumPairing p ∘ₗ l).range = d →
          Module.finrank K U + Module.finrank K T ≤
            d + ∑ i, (Module.finrank K (V i) + Module.finrank K (W i) - Module.finrank K ↥(p i).range)
```

## Table

<a id="t019"></a>
### [Table.inc_le_image](PermR107Core/Table.lean#L28)

§3 · 固定父序下联合像的逐层消元

```lean
@PermR107Core.Table.inc_le_image : ∀ {K : Type u_1} {E : Type u_2} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : Module K E] {m : ℕ} (W : Submodule K (Fin m → E)) (i : Fin m),
  PermR107Core.Table.inc W i ≤ PermR107Core.Table.imageAt W i
```

<a id="t020"></a>
### [Table.next_flag](PermR107Core/Table.lean#L32)

§3 · 固定父序下联合像的逐层消元

```lean
@PermR107Core.Table.next_flag : ∀ {K : Type u_1} {E : Type u_2} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : Module K E] {m : ℕ} (W : Submodule K (Fin m → E)) (i : Fin m),
  PermR107Core.Table.flag W (↑i + 1) = PermR107Core.Table.flag W ↑i ⊓ (LinearMap.proj i).ker
```

<a id="t021"></a>
### [Table.rank_map_inj](PermR107Core/Table.lean#L45)

§3 · 固定父序下联合像的逐层消元

```lean
@PermR107Core.Table.rank_map_inj : ∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K]
  [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] (f : E →ₗ[K] F)
  (U : Submodule K E), Function.Injective ⇑f → Module.finrank K ↥(Submodule.map f U) = Module.finrank K ↥U
```

<a id="t022"></a>
### [Table.rank_flag](PermR107Core/Table.lean#L50)

§3 · 固定父序下联合像的逐层消元

```lean
@PermR107Core.Table.rank_flag : ∀ {K : Type u_1} {E : Type u_2} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : Module K E] {m : ℕ} [FiniteDimensional K E] (W : Submodule K (Fin m → E)) (i : Fin m),
  Module.finrank K ↥(PermR107Core.Table.inc W i) + Module.finrank K ↥(PermR107Core.Table.flag W (↑i + 1)) =
    Module.finrank K ↥(PermR107Core.Table.flag W ↑i)
```

<a id="t023"></a>
### [Table.telescope](PermR107Core/Table.lean#L61)

§3 · 固定父序下联合像的逐层消元

```lean
PermR107Core.Table.telescope : ∀ (f : ℕ → ℝ) (m : ℕ), ∑ i, (f ↑i - f (↑i + 1)) = f 0 - f m
```

<a id="t024"></a>
### [Table.eliminate](PermR107Core/Table.lean#L71)

§3 · 固定父序下联合像的逐层消元

```lean
@PermR107Core.Table.eliminate : ∀ {K : Type u_1} {E : Type u_2} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : Module K E] {m : ℕ} [FiniteDimensional K E] (W : Submodule K (Fin m → E)),
  ∑ i, ↑(Module.finrank K ↥(PermR107Core.Table.inc W i)) = ↑(Module.finrank K ↥W)
```

<a id="t025"></a>
### [Table.products_le](PermR107Core/Table.lean#L88)

§3 · (idealinc)、(inj-pay) 乘子族与注入

```lean
@PermR107Core.Table.products_le : ∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K]
  [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] {m : ℕ}
  (A : Set (Fin m → E →ₗ[K] F)) (W : Submodule K (Fin m → E)) (N : Submodule K (Fin m → F)),
  (∀ q ∈ A, ∀ x ∈ W, (fun i => (q i) (x i)) ∈ N) →
    ∀ (i : Fin m), PermR107Core.Table.products A W i ≤ PermR107Core.Table.inc N i
```

<a id="t026"></a>
### [Table.products_rank](PermR107Core/Table.lean#L100)

§3 · (idealinc)、(inj-pay) 乘子族与注入

```lean
@PermR107Core.Table.products_rank : ∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K]
  [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] {m : ℕ}
  [FiniteDimensional K F] (A : Set (Fin m → E →ₗ[K] F)) (W : Submodule K (Fin m → E)),
  (∃ q ∈ A, ∀ (i : Fin m), Function.Injective ⇑(q i)) →
    ∀ (i : Fin m),
      Module.finrank K ↥(PermR107Core.Table.inc W i) ≤ Module.finrank K ↥(PermR107Core.Table.products A W i)
```

<a id="t027"></a>
### [Table.project_inj](PermR107Core/Table.lean#L112)

命题 1 · (endprice) 与配对核

```lean
@PermR107Core.Table.project_inj : ∀ {K : Type u_1} {E : Type u_2} [inst : Field K] [inst_1 : AddCommGroup E]
  [inst_2 : Module K E] {m : ℕ} (W : Submodule K (Fin m → E)), Function.Injective ⇑(PermR107Core.Table.project W)
```

<a id="t028"></a>
### [Table.actual_endpoint](PermR107Core/Table.lean#L129)

命题 1 · (endprice) 与配对核

```lean
@PermR107Core.Table.actual_endpoint : ∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K]
  [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] {m : ℕ}
  [FiniteDimensional K E] [FiniteDimensional K F] (p : Fin m → E →ₗ[K] Module.Dual K F) (W : Submodule K (Fin m → E))
  (T : Submodule K (Fin m → F)),
  Module.finrank K ↥W + Module.finrank K ↥T ≤
    Module.finrank K ↥(PermR107Core.Table.pull p W T).range + ∑ i, PermR107Core.Table.price p W T i
```

<a id="t029"></a>
### [Table.actual_endprice](PermR107Core/Table.lean#L136)

命题 1 · (endprice) 与配对核

```lean
@PermR107Core.Table.actual_endprice : ∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K]
  [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] {m : ℕ}
  [FiniteDimensional K E] [FiniteDimensional K F] (p : Fin m → E →ₗ[K] Module.Dual K F) (W : Submodule K (Fin m → E))
  (T : Submodule K (Fin m → F)) (i : Fin m) {C : ℕ},
  0 < C →
    Module.finrank K E = C →
      Module.finrank K F = C →
        Module.finrank K ↥(p i).range = C →
          ↑(PermR107Core.Table.price p W T i) / ↑C ≤
            min 1
              ((↑(Module.finrank K ↥(PermR107Core.Table.imageAt W i)) +
                  ↑(Module.finrank K ↥(PermR107Core.Table.imageAt T i))) /
                ↑C)
```

<a id="t030"></a>
### [Table.null_rank](PermR107Core/Table.lean#L149)

命题 1 · (endprice) 与配对核

```lean
@PermR107Core.Table.null_rank : ∀ {K : Type u_1} {E : Type u_2} {F : Type u_3} [inst : Field K]
  [inst_1 : AddCommGroup E] [inst_2 : Module K E] [inst_3 : AddCommGroup F] [inst_4 : Module K F] {m : ℕ}
  [FiniteDimensional K E] (p : Fin m → E →ₗ[K] Module.Dual K F) (W : Submodule K (Fin m → E))
  (T : Submodule K (Fin m → F)),
  Module.finrank K ↥(PermR107Core.Table.pull p W T).range + Module.finrank K ↥(PermR107Core.Table.nullLayer p W T) =
    Module.finrank K ↥W
```

<a id="t031"></a>
### [Table.table_budget](PermR107Core/Table.lean#L158)

命题 1 · (masterA) 联合子空间形式

```lean
@PermR107Core.Table.table_budget : ∀ {K : Type u_1} [inst : Field K] {m : ℕ} {D : ℕ → Type u_2}
  [inst_1 : (j : ℕ) → AddCommGroup (D j)] [inst_2 : (j : ℕ) → Module K (D j)] [∀ (j : ℕ), FiniteDimensional K (D j)]
  {n s : ℕ},
  2 ≤ n →
    s = n / 2 →
      ∀ (w : ℕ → ℝ),
        (∀ j ≤ n, 0 ≤ w j ∧ w j ≤ 1) →
          (∀ j ≤ n, w (n - j) = w j) →
            w s = 1 →
              w (s + 1) = 1 →
                ∀ (W : (j : ℕ) → Submodule K (Fin m → D j)) (p : (j : ℕ) → Fin m → D j →ₗ[K] Module.Dual K (D (n - j)))
                  (A : (j : ℕ) → Set (Fin m → D j →ₗ[K] D (j + 2))),
                  (∀ j ≤ n,
                      Module.finrank K ↥(PermR107Core.Table.pull (p j) (W j) (W (n - j))).range = n.choose j ^ 2) →
                    (∀ j < s, ∃ q ∈ A j, ∀ (i : Fin m), Function.Injective ⇑(q i)) →
                      (∀ j < s,
                          ∀ q ∈ A j,
                            ∀ x ∈ W j,
                              (fun i => (q i) (x i)) ∈
                                PermR107Core.Table.nullLayer (p (j + 2)) (W (j + 2)) (W (n - (j + 2)))) →
                        have V := fun i j => ↑(Module.finrank K ↥(PermR107Core.Table.inc (W j) i));
                        have Y := fun i j => ↑(Module.finrank K ↥(PermR107Core.Table.products (A j) (W j) i));
                        have P := fun i j =>
                          ↑(PermR107Core.Table.price (p j) (W j) (W (n - j)) i) / PermR107Core.layerSize n j;
                        2 ^ (n - 1) * PermR107Core.weightMass n w ≤
                          ∑ i,
                            ((P i s + P i (s + 1)) / 2 + ∑ j ∈ Finset.range s, PermR107Core.arrowPay n w (V i) (Y i) j)
```

<a id="t032"></a>
### [Table.opposite_injective](PermR107Core/Table.lean#L212)

§3 · (coprod) 所用顶次配对的补集坐标及满秩性

```lean
@PermR107Core.Table.opposite_injective : ∀ {n j : ℕ}, Function.Injective PermR107Core.Table.opposite
```

<a id="t033"></a>
### [Table.layer_dim](PermR107Core/Table.lean#L226)

§3 · (coprod) 所用顶次配对的补集坐标及满秩性

```lean
PermR107Core.Table.layer_dim : ∀ (K : Type u_1) [inst : Field K] (n j : ℕ),
  Module.finrank K (PermR107Core.Table.Layer K n j) = n.choose j
```

<a id="t034"></a>
### [Table.topPair_rank](PermR107Core/Table.lean#L231)

§3 · (coprod) 所用顶次配对的补集坐标及满秩性

```lean
@PermR107Core.Table.topPair_rank : ∀ {K : Type u_1} [inst : Field K] (n j : ℕ) {c : K},
  c ≠ 0 → Module.finrank K ↥(PermR107Core.Table.topPair n j c).range = n.choose j
```

## BudgetBlocks

<a id="t035"></a>
### [block_count](PermR107Core/BudgetBlocks.lean#L24)

引理 2 · (107-12)、(107-13) 分块计数与自适应折扣

```lean
@PermR107Core.block_count : ∀ {n a : ℕ},
  a ≤ n → ∀ (j : ℕ), ∑ t ∈ Finset.range (a + 1), PermR107Core.outside n a j t * a.choose t = n.choose j
```

<a id="t036"></a>
### [projected_block_cap](PermR107Core/BudgetBlocks.lean#L46)

引理 2 · (107-12)、(107-13) 分块计数与自适应折扣

```lean
@PermR107Core.projected_block_cap : ∀ {K : Type u_1} {X : Type u_2} [inst : Field K] [inst_1 : AddCommGroup X]
  [inst_2 : Module K X] {a r t b : ℕ} (f : X →ₗ[K] Fin b × Sym (Fin r) t → K)
  (g : (Fin b × Sym (Fin r) t → K) →ₗ[K] Fin b × Fin (a.choose t) → K),
  Module.finrank K ↥(g ∘ₗ f).range ≤ b * PermR107Core.blockCap a r t
```

<a id="t037"></a>
### [blockwise_lowrank_envelope](PermR107Core/BudgetBlocks.lean#L61)

引理 2 · (107-12)、(107-13) 分块计数与自适应折扣

```lean
@PermR107Core.blockwise_lowrank_envelope : ∀ {n a r j e : ℕ},
  a ≤ n →
    j ≤ n →
      e ≤ n →
        ∀ (L R Z : ℕ → ℕ) (V X P : ℕ),
          (∀ t ≤ a, L t ≤ PermR107Core.outside n a e t * PermR107Core.blockCap a r t) →
            (∀ t ≤ a, R t ≤ PermR107Core.outside n a e t * PermR107Core.blockCap a r (a - t)) →
              (∀ t ≤ a, Z t ≤ PermR107Core.outside n a j t * PermR107Core.blockCap a r t) →
                X ≤ ∑ t ∈ Finset.range (a + 1), Z t →
                  V ≤ X →
                    (∀ (useAmbient : ℕ → Bool),
                        P ≤
                          ∑ t ∈ Finset.range (a + 1),
                            if useAmbient t = true then PermR107Core.outside n a e t * a.choose t else L t + R t) →
                      ↑P / ↑(n.choose e) ≤ 1 - PermR107Core.blockDiscount n a r e ∧
                        ↑V / ↑(n.choose j) ≤ ↑X / ↑(n.choose j) ∧
                          ↑X / ↑(n.choose j) ≤
                            (∑ t ∈ Finset.range (a + 1),
                                ↑(PermR107Core.outside n a j t) * ↑(PermR107Core.blockCap a r t)) /
                              ↑(n.choose j)
```

## BudgetProducts

<a id="t038"></a>
### [slot_product_mem_span](PermR107Core/BudgetProducts.lean#L20)

引理 2 · (107-13) 槽乘积在对称幂中的张成与投影秩

```lean
@PermR107Core.slot_product_mem_span : ∀ {K : Type u_1} {A : Type u_2} [inst : Field K] [inst_1 : CommRing A]
  [inst_2 : Algebra K A] {a r : ℕ} (basis : Fin r → A) (slots : Fin a → A),
  (∀ (i : Fin a), slots i ∈ Submodule.span K (Set.range basis)) →
    ∀ (S : Finset (Fin a)), ∏ i ∈ S, slots i ∈ Submodule.span K (Set.range (PermR107Core.symProduct basis S.card))
```

<a id="t039"></a>
### [slot_projection_rank](PermR107Core/BudgetProducts.lean#L39)

引理 2 · (107-13) 槽乘积在对称幂中的张成与投影秩

```lean
@PermR107Core.slot_projection_rank : ∀ {K : Type u_1} {A : Type u_2} {X : Type u_3} [inst : Field K]
  [inst_1 : CommRing A] [inst_2 : Algebra K A] [inst_3 : AddCommGroup X] [inst_4 : Module K X] [FiniteDimensional K X]
  {a r b t : ℕ} (basis : Fin r → A) (slots : Fin a → A),
  (∀ (i : Fin a), slots i ∈ Submodule.span K (Set.range basis)) →
    ∀ (S : Fin (a.choose t) → Finset (Fin a)),
      (∀ (i : Fin (a.choose t)), (S i).card = t) →
        ∀ (φ : Fin b → X →ₗ[K] A →ₗ[K] K) (P : X →ₗ[K] Fin b × Fin (a.choose t) → K),
          (∀ (x : X) (j : Fin b) (i : Fin (a.choose t)), P x (j, i) = ((φ j) x) (∏ z ∈ S i, slots z)) →
            Module.finrank K ↥P.range ≤ b * PermR107Core.blockCap a r t
```

<a id="t040"></a>
### [slot_projection_rank_of_span](PermR107Core/BudgetProducts.lean#L80)

引理 2 · (107-13) 槽乘积在对称幂中的张成与投影秩

```lean
@PermR107Core.slot_projection_rank_of_span : ∀ {K : Type u_1} {A : Type u_2} {X : Type u_3} [inst : Field K]
  [inst_1 : CommRing A] [inst_2 : Algebra K A] [inst_3 : AddCommGroup X] [inst_4 : Module K X] [FiniteDimensional K X]
  {a r b t : ℕ} (slots : Fin a → A),
  Module.finrank K ↥(Submodule.span K (Set.range slots)) = r →
    ∀ (S : Fin (a.choose t) → Finset (Fin a)),
      (∀ (i : Fin (a.choose t)), (S i).card = t) →
        ∀ (φ : Fin b → X →ₗ[K] A →ₗ[K] K) (P : X →ₗ[K] Fin b × Fin (a.choose t) → K),
          (∀ (x : X) (j : Fin b) (i : Fin (a.choose t)), P x (j, i) = ((φ j) x) (∏ z ∈ S i, slots z)) →
            Module.finrank K ↥P.range ≤ b * PermR107Core.blockCap a r t
```

## BudgetPascal

<a id="t041"></a>
### [pascal_has_parent](PermR107Core/BudgetPascal.lean#L19)

引理 3(a) · 初始次水平集与相邻 Pascal 平均

```lean
@PermR107Core.pascal_has_parent : ∀ {m q : ℕ} {c : ℕ → ℝ} {γ : ℝ},
  q ≤ m + 1 → PermR107Core.pascalStep m c q ≤ γ → ∃ i ≤ m, q - 1 ≤ i ∧ i ≤ q ∧ c i ≤ γ
```

<a id="t042"></a>
### [pascal_sublevel_interval](PermR107Core/BudgetPascal.lean#L43)

引理 3(a) · 初始次水平集与相邻 Pascal 平均

```lean
@PermR107Core.pascal_sublevel_interval : ∀ {m : ℕ} {c : ℕ → ℝ} {γ : ℝ},
  PermR107Core.SublevelInterval m c γ → PermR107Core.SublevelInterval (m + 1) (PermR107Core.pascalStep m c) γ
```

<a id="t043"></a>
### [rawCap_ratio](PermR107Core/BudgetPascal.lean#L64)

引理 3(a) · 初始次水平集与相邻 Pascal 平均

```lean
@PermR107Core.rawCap_ratio : ∀ {a r u : ℕ},
  1 ≤ r → u < a → PermR107Core.rawCap a r (u + 1) * ↑(a - u + r - 1) = PermR107Core.rawCap a r u * (↑u + 1)
```

<a id="t044"></a>
### [initial_sublevel_interval](PermR107Core/BudgetPascal.lean#L78)

引理 3(a) · 初始次水平集与相邻 Pascal 平均

```lean
PermR107Core.initial_sublevel_interval : ∀ (a r : ℕ),
  1 ≤ r → ∀ (γ : ℝ), PermR107Core.SublevelInterval a (fun i => min 1 (PermR107Core.rawCap a r i)) γ
```

<a id="t045"></a>
### [cap_complement](PermR107Core/BudgetPascal.lean#L121)

引理 3(a) · (107-13) 的补次数与闭式卷积

```lean
@PermR107Core.cap_complement : ∀ {m a q : ℕ},
  a ≤ m →
    q ≤ m →
      ∀ (r : ℕ),
        PermR107Core.capRatio m a r q =
          (∑ t ∈ Finset.range (a + 1), ↑(PermR107Core.outside m a (m - q) t) * ↑(PermR107Core.blockCap a r t)) /
            ↑(m.choose (m - q))
```

<a id="t046"></a>
### [capRatio_init](PermR107Core/BudgetPascal.lean#L142)

引理 3(a) · (107-13) 的补次数与闭式卷积

```lean
PermR107Core.capRatio_init : ∀ (a r : ℕ) {q : ℕ},
  q ≤ a → PermR107Core.capRatio a a r q = min 1 (PermR107Core.rawCap a r q)
```

<a id="t047"></a>
### [capRatio_mul](PermR107Core/BudgetPascal.lean#L161)

引理 3(a) · (107-13) 的补次数与闭式卷积

```lean
@PermR107Core.capRatio_mul : ∀ {a m : ℕ},
  a ≤ m → ∀ (r q : ℕ), ↑(m.choose q) * PermR107Core.capRatio m a r q = PermR107Core.capNumerator m a r q
```

<a id="t048"></a>
### [capNumerator_pascal](PermR107Core/BudgetPascal.lean#L174)

引理 3(a) · (107-13) 的补次数与闭式卷积

```lean
@PermR107Core.capNumerator_pascal : ∀ {a m : ℕ},
  a ≤ m →
    ∀ (r q : ℕ),
      PermR107Core.capNumerator (m + 1) a r (q + 1) =
        PermR107Core.capNumerator m a r q + PermR107Core.capNumerator m a r (q + 1)
```

<a id="t049"></a>
### [capRatio_pascal](PermR107Core/BudgetPascal.lean#L190)

引理 3(a) · (107-13) 的补次数与闭式卷积

```lean
@PermR107Core.capRatio_pascal : ∀ {a m : ℕ},
  a ≤ m →
    ∀ (r : ℕ) {q : ℕ},
      q ≤ m + 1 → PermR107Core.capRatio (m + 1) a r q = PermR107Core.pascalStep m (PermR107Core.capRatio m a r) q
```

<a id="t050"></a>
### [capRatio_interval](PermR107Core/BudgetPascal.lean#L216)

引理 3(a) · 两端认证与秩下界

```lean
@PermR107Core.capRatio_interval : ∀ {m a r : ℕ},
  a ≤ m → 1 ≤ r → ∀ (γ : ℝ), PermR107Core.SublevelInterval m (PermR107Core.capRatio m a r) γ
```

<a id="t051"></a>
### [capRatio_mono_rank](PermR107Core/BudgetPascal.lean#L228)

引理 3(a) · 两端认证与秩下界

```lean
@PermR107Core.capRatio_mono_rank : ∀ {m a r R q : ℕ},
  r ≤ R → PermR107Core.capRatio m a r q ≤ PermR107Core.capRatio m a R q
```

<a id="t052"></a>
### [defect_rank_boundary](PermR107Core/BudgetPascal.lean#L237)

引理 3(a) · 两端认证与秩下界

```lean
@PermR107Core.defect_rank_boundary : ∀ {n a r lo hi q : ℕ} {γ x f : ℝ},
  a ≤ n →
    lo ≤ q →
      q ≤ hi →
        hi ≤ n →
          1 ≤ r →
            x ≤ PermR107Core.capRatio n a r q →
              γ < x →
                (1 ≤ ⌈f⌉₊ - 1 →
                    PermR107Core.capRatio n a (⌈f⌉₊ - 1) lo ≤ γ ∧ PermR107Core.capRatio n a (⌈f⌉₊ - 1) hi ≤ γ) →
                  f ≤ ↑r
```

## BudgetGreedy

<a id="t053"></a>
### [slotRank_of_basis](PermR107Core/BudgetGreedy.lean#L23)

引理 3(b,c) · 拟阵贪心、凸包及最小范数变分

```lean
@PermR107Core.slotRank_of_basis : ∀ {n : ℕ} {M : Matroid (Fin n)} {A : Finset (Fin n)} {B : Set (Fin n)},
  M.IsBasis' B ↑A → B.toFinset.card = PermR107Core.slotRank M A
```

<a id="t054"></a>
### [indep_card_le_slotRank](PermR107Core/BudgetGreedy.lean#L33)

引理 3(b,c) · 拟阵贪心、凸包及最小范数变分

```lean
@PermR107Core.indep_card_le_slotRank : ∀ {n : ℕ} {M : Matroid (Fin n)} {A I : Finset (Fin n)},
  M.Indep ↑I → I ⊆ A → I.card ≤ PermR107Core.slotRank M A
```

<a id="t055"></a>
### [greedy_chain](PermR107Core/BudgetGreedy.lean#L43)

引理 3(b,c) · 拟阵贪心、凸包及最小范数变分

```lean
@PermR107Core.greedy_chain : ∀ {n : ℕ} (M : Matroid (Fin n)) (k : ℕ) (A : ℕ → Finset (Fin n)),
  Monotone A →
    ∀ (m : ℕ), ∃ T, M.Indep ↑T ∧ T ⊆ A m ∧ T.card ≤ k ∧ ∀ a ≤ m, (A a ∩ T).card = min k (PermR107Core.slotRank M (A a))
```

<a id="t056"></a>
### [vertex_sum](PermR107Core/BudgetGreedy.lean#L88)

引理 3(b,c) · 拟阵贪心、凸包及最小范数变分

```lean
@PermR107Core.vertex_sum : ∀ {n : ℕ} (T A : Finset (Fin n)), ∑ i ∈ A, PermR107Core.vertex T i = ↑(A ∩ T).card
```

<a id="t057"></a>
### [marginal_sum_rank](PermR107Core/BudgetGreedy.lean#L94)

引理 3(b,c) · 拟阵贪心、凸包及最小范数变分

```lean
@PermR107Core.marginal_sum_rank : ∀ {n k : ℕ} {M : Matroid (Fin n)} {x : Fin n → ℝ},
  x ∈ PermR107Core.marginals M k →
    ∀ (A : Finset (Fin n)), ∑ i, x i = ↑k ∧ ∑ i ∈ A, x i ≤ ↑(min k (PermR107Core.slotRank M A))
```

<a id="t058"></a>
### [marginal_min_exists](PermR107Core/BudgetGreedy.lean#L116)

引理 3(b,c) · 拟阵贪心、凸包及最小范数变分

```lean
@PermR107Core.marginal_min_exists : ∀ {n k : ℕ} {M : Matroid (Fin n)},
  k ≤ PermR107Core.slotRank M Finset.univ →
    ∃ x ∈ PermR107Core.marginals M k, IsMinOn PermR107Core.sqNorm (PermR107Core.marginals M k) x
```

<a id="t059"></a>
### [marginal_variation](PermR107Core/BudgetGreedy.lean#L131)

引理 3(b,c) · 拟阵贪心、凸包及最小范数变分

```lean
@PermR107Core.marginal_variation : ∀ {n k : ℕ} {M : Matroid (Fin n)} {x y : Fin n → ℝ},
  x ∈ PermR107Core.marginals M k →
    IsMinOn PermR107Core.sqNorm (PermR107Core.marginals M k) x →
      y ∈ PermR107Core.marginals M k → ∑ i, x i * (y i - x i) ≥ 0
```

## BudgetSorted

<a id="t060"></a>
### [initSlots_full](PermR107Core/BudgetSorted.lean#L19)

引理 3(b) · 严格前缀饱和与方差比较

```lean
@PermR107Core.initSlots_full : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), PermR107Core.initSlots σ n = Finset.univ
```

<a id="t061"></a>
### [initSlots_sum](PermR107Core/BudgetSorted.lean#L23)

引理 3(b) · 严格前缀饱和与方差比较

```lean
@PermR107Core.initSlots_sum : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) {a : ℕ},
  a ≤ n → ∑ j ∈ Finset.range a, PermR107Core.ordered σ x j = ∑ i ∈ PermR107Core.initSlots σ a, x i
```

<a id="t062"></a>
### [initSlots_card](PermR107Core/BudgetSorted.lean#L36)

引理 3(b) · 严格前缀饱和与方差比较

```lean
@PermR107Core.initSlots_card : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) {a : ℕ}, a ≤ n → (PermR107Core.initSlots σ a).card = a
```

<a id="t063"></a>
### [ordered_sum](PermR107Core/BudgetSorted.lean#L45)

引理 3(b) · 严格前缀饱和与方差比较

```lean
@PermR107Core.ordered_sum : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (f : ℝ → ℝ),
  ∑ j ∈ Finset.range n, f (PermR107Core.ordered σ x j) = ∑ i, f (x i)
```

<a id="t064"></a>
### [strict_prefix_saturated](PermR107Core/BudgetSorted.lean#L54)

引理 3(b) · 严格前缀饱和与方差比较

```lean
@PermR107Core.strict_prefix_saturated : ∀ {n k : ℕ} {M : Matroid (Fin n)},
  k ≤ PermR107Core.slotRank M Finset.univ →
    ∀ {x : Fin n → ℝ},
      x ∈ PermR107Core.marginals M k →
        IsMinOn PermR107Core.sqNorm (PermR107Core.marginals M k) x →
          ∀ (σ : Equiv.Perm (Fin n)),
            PermR107Core.SortedPrefix (PermR107Core.ordered σ x) n →
              ∀ (i : ℕ),
                i + 1 < n →
                  PermR107Core.ordered σ x i < PermR107Core.ordered σ x (i + 1) →
                    ∑ j ∈ Finset.range (i + 1), PermR107Core.ordered σ x j =
                      ↑(min k (PermR107Core.slotRank M (PermR107Core.initSlots σ (i + 1))))
```

<a id="t065"></a>
### [strict_break_variance](PermR107Core/BudgetSorted.lean#L109)

引理 3(b) · 严格前缀饱和与方差比较

```lean
@PermR107Core.strict_break_variance : ∀ {n : ℕ} {u d : ℕ → ℝ},
  PermR107Core.SortedPrefix u n →
    ∑ j ∈ Finset.range n, u j = ∑ j ∈ Finset.range n, d j →
      (∀ (i : ℕ), i + 1 < n → u i < u (i + 1) → ∑ j ∈ Finset.range (i + 1), d j ≤ ∑ j ∈ Finset.range (i + 1), u j) →
        ∀ (c : ℝ), ∑ j ∈ Finset.range n, (u j - c) ^ 2 ≤ ∑ j ∈ Finset.range n, (d j - c) ^ 2
```

## BudgetProfile

<a id="t066"></a>
### [ordered_monotone](PermR107Core/BudgetProfile.lean#L11)

引理 3(b) · (8E) 排序、校正斜率与分段求和

```lean
@PermR107Core.ordered_monotone : ∀ {n : ℕ} (x : Fin n → ℝ),
  PermR107Core.SortedPrefix (PermR107Core.ordered (Tuple.sort x) x) n
```

<a id="t067"></a>
### [marginal_variance_comparison](PermR107Core/BudgetProfile.lean#L19)

引理 3(b) · (8E) 排序、校正斜率与分段求和

```lean
@PermR107Core.marginal_variance_comparison : ∀ {n k : ℕ} {M : Matroid (Fin n)},
  k ≤ PermR107Core.slotRank M Finset.univ →
    ∀ {x : Fin n → ℝ},
      x ∈ PermR107Core.marginals M k →
        IsMinOn PermR107Core.sqNorm (PermR107Core.marginals M k) x →
          ∀ (d : ℕ → ℝ),
            ∑ i ∈ Finset.range n, d i = ↑k →
              (∀ (A : Finset (Fin n)), ∑ i ∈ Finset.range A.card, d i ≤ ↑(min k (PermR107Core.slotRank M A))) →
                ∀ (c : ℝ), ∑ i, (x i - c) ^ 2 ≤ ∑ j ∈ Finset.range n, (d j - c) ^ 2
```

<a id="t068"></a>
### [strict_break_max](PermR107Core/BudgetProfile.lean#L35)

引理 3(b) · (8E) 排序、校正斜率与分段求和

```lean
@PermR107Core.strict_break_max : ∀ {n : ℕ} {u : ℕ → ℝ},
  PermR107Core.SortedPrefix u n →
    ∀ (b : ℝ),
      ∑ i ∈ Finset.range n, u i ≤ ↑n * b →
        (∀ (i : ℕ),
            i + 1 < n →
              u i < u (i + 1) → ∑ j ∈ Finset.range n, u j ≤ ∑ j ∈ Finset.range (i + 1), u j + (↑n - (↑i + 1)) * b) →
          ∀ i < n, u i ≤ b
```

<a id="t069"></a>
### [profStep_sum](PermR107Core/BudgetProfile.lean#L67)

引理 3(b) · (8E) 排序、校正斜率与分段求和

```lean
PermR107Core.profStep_sum : ∀ (D : ℕ → ℝ),
  D 0 = 0 →
    ∀ (n k a : ℕ), ∑ j ∈ Finset.range a, PermR107Core.profStep n k D j = ↑a * (↑k / ↑n + D n / (2 * ↑n)) - D a / 2
```

<a id="t070"></a>
### [profStep_variance](PermR107Core/BudgetProfile.lean#L74)

引理 3(b) · (8E) 排序、校正斜率与分段求和

```lean
@PermR107Core.profStep_variance : ∀ {n : ℕ} (D : ℕ → ℝ),
  D 0 = 0 →
    0 < n →
      ∀ (k : ℕ),
        ∑ j ∈ Finset.range n, (PermR107Core.profStep n k D j - ↑k / ↑n) ^ 2 =
          ∑ j ∈ Finset.range n, (D (j + 1) - D j) ^ 2 / 4 - D n ^ 2 / (4 * ↑n)
```

<a id="t071"></a>
### [segment_variance](PermR107Core/BudgetProfile.lean#L90)

引理 3(b) · (8E) 排序、校正斜率与分段求和

```lean
@PermR107Core.segment_variance : ∀ {n : ℕ} {ι : Type u_1} [inst : Fintype ι] (D : ℕ → ℝ) (J : ι → Finset ℕ) (δ : ι → ℝ),
  (↑Finset.univ).PairwiseDisjoint J →
    Finset.univ.biUnion J = Finset.range n →
      (∀ (i : ι), 0 < (J i).card) →
        (∀ (i : ι), ∀ j ∈ J i, D (j + 1) - D j = δ i / ↑(J i).card) →
          ∑ j ∈ Finset.range n, (D (j + 1) - D j) ^ 2 / 4 = ∑ i, δ i ^ 2 / (4 * ↑(J i).card)
```

<a id="t072"></a>
### [defect_profile_marginal](PermR107Core/BudgetProfile.lean#L109)

引理 3(b) · (8E) 与最大坐标

```lean
@PermR107Core.defect_profile_marginal : ∀ {n k : ℕ} (M : Matroid (Fin n)) (D : ℕ → ℝ),
  0 < n →
    D 0 = 0 →
      (∀ a ≤ n, D a ≤ D n) →
        (∀ a ≤ n, ↑a * D n ≤ ↑n * D a) →
          (∀ (A : Finset (Fin n)), (↑A.card - D A.card) / 2 ≤ ↑(PermR107Core.slotRank M A)) →
            ↑k ≤ (↑n - D n) / 2 →
              ∃ x ∈ PermR107Core.marginals M k,
                IsMinOn PermR107Core.sqNorm (PermR107Core.marginals M k) x ∧
                  (∀ (i : Fin n), x i ≤ 1 / 2) ∧
                    ∑ i, (x i - ↑k / ↑n) ^ 2 ≤ ∑ j ∈ Finset.range n, (D (j + 1) - D j) ^ 2 / 4 - D n ^ 2 / (4 * ↑n)
```

<a id="t073"></a>
### [uniform_marginal_dichotomy](PermR107Core/BudgetProfile.lean#L165)

引理 3(c) · 均匀边际或整数秩缺口

```lean
@PermR107Core.uniform_marginal_dichotomy : ∀ {n k : ℕ} (M : Matroid (Fin n)),
  1 ≤ k →
    k ≤ n / 2 →
      (∀ (A : Finset (Fin n)), k * A.card ≤ n * PermR107Core.slotRank M A) ∧
          (fun x => ↑k / ↑n) ∈ PermR107Core.marginals M k ∨
        ∃ A, A.Nonempty ∧ PermR107Core.slotRank M A ≤ (k * A.card - 1) / n
```

## MasterBudget

<a id="t074"></a>
### [PairedBlocks.joint_le](PermR107Core/MasterBudget.lean#L53)

命题 1 · (endprice) 块配对实际费用

```lean
@PermR107Core.PairedBlocks.joint_le : ∀ {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι] {C : ι → ℕ}
  {d₁ d₂ : ℕ} (B : PermR107Core.PairedBlocks K ι C d₁ d₂), d₁ + d₂ ≤ B.jointRank + ∑ i, B.cost i
```

<a id="t075"></a>
### [PairedBlocks.cost_le](PermR107Core/MasterBudget.lean#L58)

命题 1 · (endprice) 块配对实际费用

```lean
@PermR107Core.PairedBlocks.cost_le : ∀ {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι] {C : ι → ℕ}
  {d₁ d₂ : ℕ} (B : PermR107Core.PairedBlocks K ι C d₁ d₂) (i : ι), B.cost i ≤ min (C i) (B.L i + B.R i)
```

<a id="t076"></a>
### [PairedBlocks.price_le](PermR107Core/MasterBudget.lean#L65)

命题 1 · (endprice) 块配对实际费用

```lean
@PermR107Core.PairedBlocks.price_le : ∀ {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι] {C : ι → ℕ}
  {d₁ d₂ : ℕ} (B : PermR107Core.PairedBlocks K ι C d₁ d₂) (i : ι),
  0 < C i → ↑(B.cost i) / ↑(C i) ≤ min 1 ((↑(B.L i) + ↑(B.R i)) / ↑(C i))
```

<a id="t077"></a>
### [layer_projection_bound](PermR107Core/MasterBudget.lean#L75)

引理 2 · (107-12)、(107-13) 从配对与投影取界

```lean
@PermR107Core.layer_projection_bound : ∀ {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι] {d₁ : ℕ}
  (Z : ι → ℕ) (l : PermR107Core.Coordinates K d₁ →ₗ[K] (i : ι) → PermR107Core.Coordinates K (Z i)),
  Function.Injective ⇑l → d₁ ≤ ∑ i, Z i
```

<a id="t078"></a>
### [blockwise_lowrank_from_pairing](PermR107Core/MasterBudget.lean#L84)

引理 2 · (107-12)、(107-13) 从配对与投影取界

```lean
@PermR107Core.blockwise_lowrank_from_pairing : ∀ {K : Type u_1} [inst : Field K] {d₁ d₂ n a r e j V X : ℕ},
  a ≤ n →
    e ≤ n →
      j ≤ n →
        ∀ (B : PermR107Core.PairedBlocks K (Fin (a + 1)) (fun t => PermR107Core.outside n a e ↑t * a.choose ↑t) d₁ d₂)
          (Z : ℕ → ℕ) (l : PermR107Core.Coordinates K X →ₗ[K] (t : Fin (a + 1)) → PermR107Core.Coordinates K (Z ↑t)),
          Function.Injective ⇑l →
            V ≤ X →
              (∀ (t : Fin (a + 1)), B.L t ≤ PermR107Core.outside n a e ↑t * PermR107Core.blockCap a r ↑t) →
                (∀ (t : Fin (a + 1)), B.R t ≤ PermR107Core.outside n a e ↑t * PermR107Core.blockCap a r (a - ↑t)) →
                  (∀ t ≤ a, Z t ≤ PermR107Core.outside n a j t * PermR107Core.blockCap a r t) →
                    ↑(d₁ + d₂ - B.jointRank) / ↑(n.choose e) ≤ 1 - PermR107Core.blockDiscount n a r e ∧
                      ↑V / ↑(n.choose j) ≤ ↑X / ↑(n.choose j) ∧
                        ↑X / ↑(n.choose j) ≤
                          (∑ t ∈ Finset.range (a + 1),
                              ↑(PermR107Core.outside n a j t) * ↑(PermR107Core.blockCap a r t)) /
                            ↑(n.choose j)
```

<a id="t079"></a>
### [master_weighted_budget](PermR107Core/MasterBudget.lean#L129)

命题 1 · (masterA) 特征零域坐标形式

```lean
@PermR107Core.master_weighted_budget : ∀ {K : Type u_1} {ι : Type u_2} [inst : Field K] [inst_1 : Fintype ι]
  [CharZero K] {n s : ℕ},
  2 ≤ n →
    s = n / 2 →
      ∀ (w : ℕ → ℝ),
        (∀ j ≤ n, 0 ≤ w j ∧ w j ≤ 1) →
          (∀ j ≤ n, w (n - j) = w j) →
            w s = 1 →
              w (s + 1) = 1 →
                ∀ (V N : PermR107Core.IncrementTable K ι n)
                  (Y : ι → (j : ℕ) → Submodule K (PermR107Core.Coordinates K (n.choose (j + 2)))),
                  (∀ j ≤ n, PermR107Core.width V j = n.choose j ^ 2 + PermR107Core.width N j) →
                    (∀ (i : ι), ∀ j < s, Y i j ≤ N i (j + 2)) →
                      (∀ (i : ι), ∀ j < s, ∃ Q, Function.Injective ⇑Q) →
                        ∀
                          (B :
                            (e : ℕ) →
                              e = s ∨ e = s + 1 →
                                PermR107Core.PairedBlocks K ι (fun x => n.choose e) (PermR107Core.width V e)
                                  (PermR107Core.width V (n - e))),
                          (∀ (e : ℕ) (h : e = s ∨ e = s + 1), (B e h).jointRank = n.choose e ^ 2) →
                            2 ^ (n - 1) * PermR107Core.weightMass n w ≤
                              ∑ i,
                                ((↑((B s (Or.inl rfl)).cost i) / PermR107Core.layerSize n s +
                                      ↑((B (s + 1) (Or.inr rfl)).cost i) / PermR107Core.layerSize n (s + 1)) /
                                    2 +
                                  ∑ j ∈ Finset.range s, PermR107Core.incrementPay V Y w i j)
```

<a id="t080"></a>
### [degree_window](PermR107Core/MasterBudget.lean#L179)

引理 3(a,b) · 论文的两个精确端点、取整与分段 (8E)

```lean
@PermR107Core.degree_window : ∀ {j n : ℕ},
  j ≤ n →
    ↑n / 2 - 4 / 5 * √↑n ≤ ↑j →
      ↑j ≤ ↑n / 2 + 1 → (n - 1) / 2 ≤ n - j ∧ n - j ≤ PermR107Core.upperDegree n ∧ PermR107Core.upperDegree n ≤ n
```

<a id="t081"></a>
### [capacity_to_profile](PermR107Core/MasterBudget.lean#L200)

引理 3(a,b) · 论文的两个精确端点、取整与分段 (8E)

```lean
@PermR107Core.capacity_to_profile : ∀ {n j : ℕ} {γ x : ℝ} (M : Matroid (Fin n)) (D : ℕ → ℝ),
  0 < n →
    j ≤ n →
      γ < x →
        ↑n / 2 - 4 / 5 * √↑n ≤ ↑j →
          ↑j ≤ ↑n / 2 + 1 →
            D 0 = 0 →
              D n ≤ ↑n →
                (∀ a ≤ n, D a ≤ D n) →
                  (∀ a ≤ n, ↑a * D n ≤ ↑n * D a) →
                    (∀ (A : Finset (Fin n)), A.Nonempty → 1 ≤ PermR107Core.slotRank M A) →
                      (∀ (A : Finset (Fin n)),
                          A.Nonempty →
                            x ≤
                              (∑ t ∈ Finset.range (A.card + 1),
                                  ↑(PermR107Core.outside n A.card j t) *
                                    ↑(PermR107Core.blockCap A.card (PermR107Core.slotRank M A) t)) /
                                ↑(n.choose j)) →
                        (∀ (a : ℕ),
                            1 ≤ a →
                              a ≤ n →
                                have r := ⌈(↑a - D a) / 2⌉₊ - 1;
                                1 ≤ r →
                                  PermR107Core.capRatio n a r ((n - 1) / 2) ≤ γ ∧
                                    PermR107Core.capRatio n a r (PermR107Core.upperDegree n) ≤ γ) →
                          ∀ {ι : Type u_1} [inst : Fintype ι] (J : ι → Finset ℕ) (δ : ι → ℝ),
                            (↑Finset.univ).PairwiseDisjoint J →
                              Finset.univ.biUnion J = Finset.range n →
                                (∀ (i : ι), 0 < (J i).card) →
                                  (∀ (i : ι), ∀ t ∈ J i, D (t + 1) - D t = δ i / ↑(J i).card) →
                                    have k := ⌊(↑n - D n) / 2⌋₊;
                                    ∃ π ∈ PermR107Core.marginals M k,
                                      IsMinOn PermR107Core.sqNorm (PermR107Core.marginals M k) π ∧
                                        (∀ (i : Fin n), π i ≤ 1 / 2) ∧
                                          ∑ i, (π i - ↑k / ↑n) ^ 2 ≤
                                            ∑ i, δ i ^ 2 / (4 * ↑(J i).card) - D n ^ 2 / (4 * ↑n)
```

## Tangent

<a id="t082"></a>
### [tangent_identity](PermR107Core/Tangent.lean#L17)

命题 3 · (107-1) 接触恒等式、逐点及期望估计

```lean
@PermR107Core.tangent_identity : ∀ {a u b c : ℝ},
  c = a * (2 * (u + b)) - u ^ 2 → ∀ (x : ℝ), x ^ 2 + 2 * b * x - c - 2 * (u + b) * (x - a) = (x - u) ^ 2
```

<a id="t083"></a>
### [tangent_majorant](PermR107Core/Tangent.lean#L22)

命题 3 · (107-1) 接触恒等式、逐点及期望估计

```lean
@PermR107Core.tangent_majorant : ∀ {a u b c x : ℝ},
  0 < 2 * (u + b) → c = a * (2 * (u + b)) - u ^ 2 → max (x - a) 0 ^ 2 ≤ (x ^ 2 + 2 * b * x - c) ^ 2 / (2 * (u + b)) ^ 2
```

<a id="t084"></a>
### [tangent_expectation](PermR107Core/Tangent.lean#L34)

命题 3 · (107-1) 接触恒等式、逐点及期望估计

```lean
@PermR107Core.tangent_expectation : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) {a u b c : ℝ},
  (∀ (i : ι), 0 ≤ p i) →
    0 < 2 * (u + b) →
      c = a * (2 * (u + b)) - u ^ 2 →
        ∑ i, p i * max (x i - a) 0 ^ 2 ≤ (∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2) / (2 * (u + b)) ^ 2
```

<a id="t085"></a>
### [quadratic_moments](PermR107Core/Tangent.lean#L43)

命题 3 · (107-1) 接触恒等式、逐点及期望估计

```lean
@PermR107Core.quadratic_moments : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) {v : ℝ},
  ∑ i, p i = 1 →
    ∑ i, p i * x i = 0 →
      ∑ i, p i * x i ^ 2 = v →
        ∀ (b c : ℝ),
          ∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2 =
            ∑ i, p i * x i ^ 4 + 4 * b * ∑ i, p i * x i ^ 3 + (4 * b ^ 2 - 2 * c) * v + c ^ 2
```

<a id="t086"></a>
### [tangent_bound](PermR107Core/Tangent.lean#L55)

命题 3 · (107-1) 接触恒等式、逐点及期望估计

```lean
@PermR107Core.tangent_bound : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) {a u b c v κ R : ℝ},
  (∀ (i : ι), 0 ≤ p i) →
    ∑ i, p i = 1 →
      ∑ i, p i * x i = 0 →
        ∑ i, p i * x i ^ 2 = v →
          ∑ i, p i * x i ^ 3 ≤ κ * v →
            ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R →
              0 ≤ b →
                0 < 2 * (u + b) →
                  c = a * (2 * (u + b)) - u ^ 2 →
                    ∑ i, p i * max (x i - a) 0 ^ 2 ≤
                      (R + (v - c) ^ 2 + 4 * b ^ 2 * v + 4 * b * κ * v) / (2 * (u + b)) ^ 2
```

## Truncation

<a id="t087"></a>
### [contact_constant](PermR107Core/Truncation.lean#L11)

命题 3 · (107-1)

```lean
@PermR107Core.contact_constant : ∀ {a b c : ℝ},
  0 ≤ a ^ 2 + 2 * a * b - c → c = a * (2 * (a + √(a ^ 2 + 2 * a * b - c) + b)) - (a + √(a ^ 2 + 2 * a * b - c)) ^ 2
```

<a id="t088"></a>
### [safe_quadratic_truncation](PermR107Core/Truncation.lean#L17)

命题 3 · (107-1)

```lean
@PermR107Core.safe_quadratic_truncation : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) {a b c v κ R : ℝ},
  (∀ (i : ι), 0 ≤ p i) →
    ∑ i, p i = 1 →
      ∑ i, p i * x i = 0 →
        ∑ i, p i * x i ^ 2 = v →
          ∑ i, p i * x i ^ 3 ≤ κ * v →
            ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R →
              0 < a →
                0 ≤ b →
                  0 < a ^ 2 + 2 * a * b - c →
                    have u := a + √(a ^ 2 + 2 * a * b - c);
                    have D := 2 * (u + b);
                    a < u ∧
                      0 < D ∧
                        c = a * D - u ^ 2 ∧
                          ∑ i, p i * max (x i - a) 0 ^ 2 ≤ (∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2) / D ^ 2 ∧
                            (∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2) / D ^ 2 ≤
                              (R + (v - c) ^ 2 + 4 * b ^ 2 * v + 4 * b * κ * v) / (4 * (u + b) ^ 2)
```

<a id="t089"></a>
### [safe_quadratic_four](PermR107Core/Truncation.lean#L38)

命题 3 · (107-2)

```lean
@PermR107Core.safe_quadratic_four : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) {a v κ R : ℝ},
  (∀ (i : ι), 0 ≤ p i) →
    ∑ i, p i = 1 →
      ∑ i, p i * x i = 0 →
        ∑ i, p i * x i ^ 2 = v →
          ∑ i, p i * x i ^ 3 ≤ κ * v →
            ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R →
              1 / 16 ≤ a →
                0 ≤ v →
                  ∑ i, p i * max (x i - a) 0 ^ 2 ≤
                    (R + v ^ 2 / 4 + 64 * v ^ 3 + 16 * κ * v ^ 2) / (4 * PermR107Core.D4 a v ^ 2)
```

<a id="t090"></a>
### [D4_ratio_mono](PermR107Core/Truncation.lean#L59)

命题 3 · (107-2) 后的全商单调性

```lean
@PermR107Core.D4_ratio_mono : ∀ {a r s : ℝ},
  1 / 16 ≤ a → 0 ≤ r → r ≤ s → 4 * s < a → r / PermR107Core.D4 a r ^ 2 ≤ s / PermR107Core.D4 a s ^ 2
```

<a id="t091"></a>
### [full_quotient_monotonicity](PermR107Core/Truncation.lean#L88)

命题 3 · (107-2) 后的全商单调性

```lean
@PermR107Core.full_quotient_monotonicity : ∀ {ι : Type u_1} [inst : Fintype ι] (A : ι → ℝ) (i l : ι → ℕ),
  (∀ (j : ι), 0 ≤ A j) →
    (∀ (j : ι), 1 ≤ l j) →
      ∀ {a w z w' z' : ℝ},
        1 / 16 ≤ a →
          0 ≤ w →
            0 ≤ z →
              w ≤ w' →
                z ≤ z' →
                  4 * (w' * z') < a →
                    w * PermR107Core.pricePolynomial A i l w z / PermR107Core.D4 a (w * z) ^ 2 ≤
                      w' * PermR107Core.pricePolynomial A i l w' z' / PermR107Core.D4 a (w' * z') ^ 2
```

## Paired

<a id="t092"></a>
### [L22_ge_one](PermR107Core/Paired.lean#L16)

§5 · (32c) 前的正定二次型与单位方形

```lean
@PermR107Core.L22_ge_one : ∀ {r : ℝ}, 0 < r → 1 ≤ PermR107Core.L22 r
```

<a id="t093"></a>
### [pair_factor](PermR107Core/Paired.lean#L20)

§5 · (32c) 前的正定二次型与单位方形

```lean
@PermR107Core.pair_factor : ∀ {r : ℝ},
  0 < r → ∀ (u v : ℝ), PermR107Core.pairNormSq r u v = u ^ 2 + PermR107Core.L22 r * (v + PermR107Core.slope r * u) ^ 2
```

<a id="t094"></a>
### [dual_factor](PermR107Core/Paired.lean#L26)

§5 · (32c) 前的正定二次型与单位方形

```lean
@PermR107Core.dual_factor : ∀ {r : ℝ},
  0 < r → ∀ (x y : ℝ), PermR107Core.dualNormSq r x y = x ^ 2 + 2 * PermR107Core.slope r * y * (y - x)
```

<a id="t095"></a>
### [unit_square_dual](PermR107Core/Paired.lean#L36)

§5 · (32c) 前的正定二次型与单位方形

```lean
@PermR107Core.unit_square_dual : ∀ {r x y : ℝ},
  0 < r → r ≤ 1 → x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → PermR107Core.dualNormSq r x y ≤ 1
```

<a id="t096"></a>
### [pair_cauchy](PermR107Core/Paired.lean#L52)

§5 · (32c) 前的正定二次型与单位方形

```lean
@PermR107Core.pair_cauchy : ∀ {r : ℝ},
  0 < r → ∀ (x y u v : ℝ), (x * u + y * v) ^ 2 ≤ PermR107Core.dualNormSq r x y * PermR107Core.pairNormSq r u v
```

<a id="t097"></a>
### [paired_psd](PermR107Core/Paired.lean#L61)

§5 · (32c) 前的正定二次型与单位方形

```lean
@PermR107Core.paired_psd : ∀ {r x y : ℝ},
  0 < r →
    r ≤ 1 →
      x ∈ Set.Icc 0 1 →
        y ∈ Set.Icc 0 1 →
          ∀ (u v : ℝ),
            (x * u + y * v) ^ 2 ≤
              PermR107Core.L11 r * u ^ 2 + 2 * PermR107Core.L12 r * u * v + PermR107Core.L22 r * v ^ 2
```

<a id="t098"></a>
### [centered_norm_reduction](PermR107Core/Paired.lean#L73)

§5 · (32c) 中心化

```lean
@PermR107Core.centered_norm_reduction : ∀ {ι : Type u_1} [inst : Fintype ι] (e x z : ι → ℝ) {r m y : ℝ},
  ∑ i, e i ^ 2 = 1 →
    ∑ i, e i * x i = m →
      ∑ i, e i * z i = y →
        ∑ i, PermR107Core.dualNormSq r (x i) (z i) ≤ y →
          ∑ i, PermR107Core.dualNormSq r (x i - m * e i) (z i - y * e i) ≤ y - y ^ 2 / PermR107Core.L22 r
```

<a id="t099"></a>
### [charge_id](PermR107Core/Paired.lean#L90)

§5 · (32c) 精确最大值、取等与加权合并

```lean
@PermR107Core.charge_id : ∀ {C b χ : ℝ},
  0 < b →
    0 ≤ χ →
      ∀ (y : ℝ),
        (b * y + PermR107Core.charge C b χ) ^ 2 - C ^ 2 * (y - χ * y ^ 2) =
          (√(b ^ 2 + χ * C ^ 2) * y - PermR107Core.charge C b χ) ^ 2
```

<a id="t100"></a>
### [paired_charge_32c](PermR107Core/Paired.lean#L98)

§5 · (32c) 精确最大值、取等与加权合并

```lean
@PermR107Core.paired_charge_32c : ∀ {C b χ y : ℝ},
  0 < b → 0 ≤ χ → 0 ≤ y → 0 ≤ y - χ * y ^ 2 → C * √(y - χ * y ^ 2) - b * y ≤ C ^ 2 / (2 * (b + √(b ^ 2 + χ * C ^ 2)))
```

<a id="t101"></a>
### [charge_attained](PermR107Core/Paired.lean#L110)

§5 · (32c) 精确最大值、取等与加权合并

```lean
@PermR107Core.charge_attained : ∀ {C b χ : ℝ},
  0 ≤ C → 0 < b → 0 ≤ χ → ∃ y, 0 ≤ y ∧ 0 ≤ y - χ * y ^ 2 ∧ C * √(y - χ * y ^ 2) - b * y = PermR107Core.charge C b χ
```

<a id="t102"></a>
### [paired_cost](PermR107Core/Paired.lean#L137)

§5 · (32c) 精确最大值、取等与加权合并

```lean
@PermR107Core.paired_cost : ∀ {A E B b y : ℝ},
  0 ≤ A →
    0 ≤ E →
      0 < B →
        0 < b →
          0 ≤ y →
            0 ≤ y - y ^ 2 / B → A * √(y - y ^ 2 / B) + E * √y - b * y ≤ PermR107Core.charge (A + E) b (A / (A + E) / B)
```

## JacobiRoots

<a id="t103"></a>
### [Jacobi.L_pos](PermR107Core/JacobiRoots.lean#L20)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.L_pos : ∀ {v : ℝ}, 0 < v → ∀ (h : ℝ), 0 < PermR107Core.Jacobi.L v h
```

<a id="t104"></a>
### [Jacobi.F_L](PermR107Core/JacobiRoots.lean#L27)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.F_L : ∀ {v : ℝ}, 0 < v → ∀ (h : ℝ), PermR107Core.Jacobi.F v h (PermR107Core.Jacobi.L v h) = 0
```

<a id="t105"></a>
### [Jacobi.F_factor](PermR107Core/JacobiRoots.lean#L31)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.F_factor : ∀ {v : ℝ},
  0 < v →
    ∀ (h x : ℝ), PermR107Core.Jacobi.F v h x = (x - PermR107Core.Jacobi.L v h) * (x + (PermR107Core.Jacobi.L v h - h))
```

<a id="t106"></a>
### [Jacobi.L_sub_pos](PermR107Core/JacobiRoots.lean#L37)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.L_sub_pos : ∀ {v : ℝ}, 0 < v → ∀ (h : ℝ), 0 < PermR107Core.Jacobi.L v h - h
```

<a id="t107"></a>
### [Jacobi.F_pos_iff](PermR107Core/JacobiRoots.lean#L43)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.F_pos_iff : ∀ {v h x : ℝ},
  0 < v → 0 < x → (0 < PermR107Core.Jacobi.F v h x ↔ PermR107Core.Jacobi.L v h < x)
```

<a id="t108"></a>
### [Jacobi.B_at_a](PermR107Core/JacobiRoots.lean#L46)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
PermR107Core.Jacobi.B_at_a : ∀ (a v h : ℝ), PermR107Core.Jacobi.B a v a + a * h = -PermR107Core.Jacobi.F v h a
```

<a id="t109"></a>
### [Jacobi.gap_right](PermR107Core/JacobiRoots.lean#L52)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.gap_right : ∀ {a v m d : ℝ},
  0 < a →
    0 < v →
      0 ≤ m → 0 < d → ∀ (h : ℝ), ∃ x, max a (PermR107Core.Jacobi.L v h) < x ∧ 0 < PermR107Core.Jacobi.gap a v h d m x
```

<a id="t110"></a>
### [Jacobi.gap_past_root](PermR107Core/JacobiRoots.lean#L78)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.gap_past_root : ∀ {a v h x y m d : ℝ},
  0 < a →
    0 < v →
      0 ≤ m →
        max a (PermR107Core.Jacobi.L v h) < x →
          0 < PermR107Core.Jacobi.B a v x + a * h →
            PermR107Core.Jacobi.gap a v h d m x = 0 → x < y → 0 < PermR107Core.Jacobi.gap a v h d m y
```

<a id="t111"></a>
### [Jacobi.unique_gap_root](PermR107Core/JacobiRoots.lean#L101)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.unique_gap_root : ∀ {a v m d : ℝ},
  0 < a →
    0 < v →
      0 ≤ m →
        0 < d →
          ∀ (h : ℝ),
            ∃! u,
              max a (PermR107Core.Jacobi.L v h) < u ∧
                0 < PermR107Core.Jacobi.B a v u + a * h ∧ PermR107Core.Jacobi.gap a v h d m u = 0
```

<a id="t112"></a>
### [Jacobi.root_iff](PermR107Core/JacobiRoots.lean#L136)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.root_iff : ∀ {a v h u d : ℝ},
  0 < v →
    (PermR107Core.Jacobi.IsRoot a v h d u ↔
      max a (PermR107Core.Jacobi.L v h) < u ∧
        0 < PermR107Core.Jacobi.B a v u + a * h ∧ PermR107Core.Jacobi.gap a v h d a u = 0)
```

<a id="t113"></a>
### [Jacobi.jacobi_root_unique](PermR107Core/JacobiRoots.lean#L144)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.jacobi_root_unique : ∀ {a v d : ℝ},
  0 < a → 0 < v → 0 < d → ∀ (h : ℝ), ∃! u, PermR107Core.Jacobi.IsRoot a v h d u
```

<a id="t114"></a>
### [Jacobi.L_zero](PermR107Core/JacobiRoots.lean#L152)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.L_zero : ∀ {v : ℝ}, 0 < v → PermR107Core.Jacobi.L v 0 = √v
```

<a id="t115"></a>
### [Jacobi.zero_root_unique](PermR107Core/JacobiRoots.lean#L158)

命题 4(a,b) · (107-4) 与零斜率方程的存在唯一性

```lean
@PermR107Core.Jacobi.zero_root_unique : ∀ {a v R : ℝ},
  0 < a → 0 < v → 0 < R → ∃! u, PermR107Core.Jacobi.IsZeroRoot a v R u
```

## JacobiBranches

<a id="t116"></a>
### [Jacobi.gap_identity](PermR107Core/JacobiBranches.lean#L12)

命题 4(b,c) · 负斜率及正边界向零斜率分支的归约

```lean
PermR107Core.Jacobi.gap_identity : ∀ (a v h R x : ℝ),
  PermR107Core.Jacobi.gap a v h (PermR107Core.Jacobi.delta v R h) a x =
    (v + a * x) * ((x ^ 2 - v) * PermR107Core.Jacobi.B a v x - R) +
      (h * v - x * PermR107Core.Jacobi.B a v x) * (h * v + a * (x ^ 2 - v))
```

<a id="t117"></a>
### [Jacobi.lt_zero_root](PermR107Core/JacobiBranches.lean#L19)

命题 4(b,c) · 负斜率及正边界向零斜率分支的归约

```lean
@PermR107Core.Jacobi.lt_zero_root : ∀ {a v x y R : ℝ},
  0 < a →
    PermR107Core.Jacobi.IsZeroRoot a v R y → a < x → v < x ^ 2 → (x ^ 2 - v) * PermR107Core.Jacobi.B a v x < R → x < y
```

<a id="t118"></a>
### [Jacobi.negative_slope_branch](PermR107Core/JacobiBranches.lean#L28)

命题 4(b,c) · 负斜率及正边界向零斜率分支的归约

```lean
@PermR107Core.Jacobi.negative_slope_branch : ∀ {a v h u y R : ℝ},
  0 < a →
    0 < v →
      PermR107Core.Jacobi.IsRoot a v h (PermR107Core.Jacobi.delta v R h) u →
        PermR107Core.Jacobi.slope a v h u < 0 →
          PermR107Core.Jacobi.IsZeroRoot a v R y →
            0 < PermR107Core.Jacobi.star a v y ∧ PermR107Core.Jacobi.star a v y < h ∧ PermR107Core.Jacobi.L v h < y
```

<a id="t119"></a>
### [Jacobi.boundary_zero_branch](PermR107Core/JacobiBranches.lean#L59)

命题 4(b,c) · 负斜率及正边界向零斜率分支的归约

```lean
@PermR107Core.Jacobi.boundary_zero_branch : ∀ {a v h y R : ℝ},
  0 < a →
    0 < v →
      0 < h →
        PermR107Core.Jacobi.delta v R h = 0 →
          PermR107Core.Jacobi.IsZeroRoot a v R y →
            ¬(a < PermR107Core.Jacobi.L v h ∧
                  0 ≤
                    PermR107Core.Jacobi.L v h ^ 2 - 2 * a * PermR107Core.Jacobi.L v h +
                      v ^ 2 / PermR107Core.Jacobi.L v h ^ 2) →
              0 < PermR107Core.Jacobi.star a v y ∧ PermR107Core.Jacobi.star a v y < h ∧ PermR107Core.Jacobi.L v h < y
```

<a id="t120"></a>
### [Jacobi.star_root](PermR107Core/JacobiBranches.lean#L90)

命题 4(b,c) · 负斜率及正边界向零斜率分支的归约

```lean
@PermR107Core.Jacobi.star_root : ∀ {a v h y R : ℝ},
  0 < a →
    0 < v →
      PermR107Core.Jacobi.IsZeroRoot a v R y →
        PermR107Core.Jacobi.star a v y < h →
          PermR107Core.Jacobi.L v h < y →
            0 < PermR107Core.Jacobi.delta v R (PermR107Core.Jacobi.star a v y) ∧
              PermR107Core.Jacobi.IsRoot a v (PermR107Core.Jacobi.star a v y)
                  (PermR107Core.Jacobi.delta v R (PermR107Core.Jacobi.star a v y)) y ∧
                PermR107Core.Jacobi.slope a v (PermR107Core.Jacobi.star a v y) y = 0
```

## JacobiLaws

<a id="t121"></a>
### [Jacobi.ExactLaw.feasible](PermR107Core/JacobiLaws.lean#L30)

命题 4 · 可行矩、互补松弛与接触

```lean
@PermR107Core.Jacobi.ExactLaw.feasible : ∀ {ι : Type u_1} [inst : Fintype ι] {v h κ R : ℝ} {p x : ι → ℝ},
  PermR107Core.Jacobi.ExactLaw v h R p x → 0 < v → h ≤ κ → PermR107Core.Jacobi.Feasible v κ R p x
```

<a id="t122"></a>
### [Jacobi.Feasible.residual](PermR107Core/JacobiLaws.lean#L50)

命题 4 · 可行矩、互补松弛与接触

```lean
@PermR107Core.Jacobi.Feasible.residual : ∀ {ι : Type u_1} [inst : Fintype ι] {v κ R : ℝ} {p x : ι → ℝ},
  PermR107Core.Jacobi.Feasible v κ R p x →
    ∀ (h : ℝ),
      ∑ i, p i * PermR107Core.Jacobi.F v h (x i) ^ 2 =
        ∑ i, p i * x i ^ 4 - v ^ 2 + h ^ 2 * v - 2 * h * ∑ i, p i * x i ^ 3
```

<a id="t123"></a>
### [Jacobi.Feasible.lower_skew](PermR107Core/JacobiLaws.lean#L58)

命题 4 · 可行矩、互补松弛与接触

```lean
@PermR107Core.Jacobi.Feasible.lower_skew : ∀ {ι : Type u_1} [inst : Fintype ι] {v κ R : ℝ} {p x : ι → ℝ},
  PermR107Core.Jacobi.Feasible v κ R p x → 0 < v → -√(R / v) ≤ κ
```

<a id="t124"></a>
### [Jacobi.Feasible.upper_skew](PermR107Core/JacobiLaws.lean#L68)

命题 4 · 可行矩、互补松弛与接触

```lean
@PermR107Core.Jacobi.Feasible.upper_skew : ∀ {ι : Type u_1} [inst : Fintype ι] {v κ R : ℝ} {p x : ι → ℝ},
  PermR107Core.Jacobi.Feasible v κ R p x → 0 < v → ∑ i, p i * x i ^ 3 ≤ √(R / v) * v
```

<a id="t125"></a>
### [Jacobi.exact_tangent_optimum](PermR107Core/JacobiLaws.lean#L84)

命题 4 · 可行矩、互补松弛与接触

```lean
@PermR107Core.Jacobi.exact_tangent_optimum : ∀ {ι : Type u_1} [inst : Fintype ι] {a v h κ R u b c : ℝ} {p x : ι → ℝ}
  {ι' : Type u_2} [inst_1 : Fintype ι'] {q y : ι' → ℝ},
  PermR107Core.Jacobi.ExactLaw v h R p x →
    PermR107Core.Jacobi.Feasible v κ R q y →
      0 ≤ b →
        0 < 2 * (u + b) →
          c = a * (2 * (u + b)) - u ^ 2 →
            b = 0 ∨ ∑ i, q i * y i ^ 3 ≤ h * v →
              (∀ (i : ι), (x i ^ 2 + 2 * b * x i - c) ^ 2 = max (x i - a) 0 ^ 2 * (2 * (u + b)) ^ 2) →
                PermR107Core.Jacobi.value a q y ≤ PermR107Core.Jacobi.value a p x
```

<a id="t126"></a>
### [Jacobi.upper_contact](PermR107Core/JacobiLaws.lean#L102)

命题 4 · 可行矩、互补松弛与接触

```lean
@PermR107Core.Jacobi.upper_contact : ∀ {a u b c : ℝ},
  a < u → c = a * (2 * (u + b)) - u ^ 2 → (u ^ 2 + 2 * b * u - c) ^ 2 = max (u - a) 0 ^ 2 * (2 * (u + b)) ^ 2
```

<a id="t127"></a>
### [Jacobi.lower_contact](PermR107Core/JacobiLaws.lean#L107)

命题 4 · 可行矩、互补松弛与接触

```lean
@PermR107Core.Jacobi.lower_contact : ∀ {a u b c x : ℝ},
  x < a → x ^ 2 + 2 * b * x - c = 0 → (x ^ 2 + 2 * b * x - c) ^ 2 = max (x - a) 0 ^ 2 * (2 * (u + b)) ^ 2
```

## JacobiQuadrature

<a id="t128"></a>
### [Jacobi.low_roots](PermR107Core/JacobiQuadrature.lean#L11)

命题 4(a) · (107-4)、(107-5) 三节点求积与再生核

```lean
@PermR107Core.Jacobi.low_roots : ∀ {a v h u b c : ℝ},
  0 < a →
    0 < v →
      a < u →
        0 < PermR107Core.Jacobi.F v h u →
          c = a * (2 * (u + b)) - u ^ 2 →
            (2 * b + h) * v = (v - c) * u →
              ∃ x y, x < y ∧ y < a ∧ x + y = -2 * b ∧ x * y = -c ∧ v + x * u < 0 ∧ 0 < v + y * u
```

<a id="t129"></a>
### [Jacobi.weights_three](PermR107Core/JacobiQuadrature.lean#L44)

命题 4(a) · (107-4)、(107-5) 三节点求积与再生核

```lean
@PermR107Core.Jacobi.weights_three : ∀ {u x y : ℝ},
  x < y →
    y < u →
      ∀ (v : ℝ),
        PermR107Core.Jacobi.weight v x y u + PermR107Core.Jacobi.weight v y x u + PermR107Core.Jacobi.weight v u x y =
            1 ∧
          PermR107Core.Jacobi.weight v x y u * x + PermR107Core.Jacobi.weight v y x u * y +
                PermR107Core.Jacobi.weight v u x y * u =
              0 ∧
            PermR107Core.Jacobi.weight v x y u * x ^ 2 + PermR107Core.Jacobi.weight v y x u * y ^ 2 +
                PermR107Core.Jacobi.weight v u x y * u ^ 2 =
              v
```

<a id="t130"></a>
### [Jacobi.quadrature_three](PermR107Core/JacobiQuadrature.lean#L59)

命题 4(a) · (107-4)、(107-5) 三节点求积与再生核

```lean
@PermR107Core.Jacobi.quadrature_three : ∀ {v h R u b c x y : ℝ},
  0 < v →
    x < y →
      y < u →
        x + y = -2 * b →
          x * y = -c →
            v + x * u < 0 →
              0 < v + y * u →
                0 < v - c →
                  (2 * b + h) * v = (v - c) * u →
                    PermR107Core.Jacobi.delta v R h = (v - c) * PermR107Core.Jacobi.F v h u →
                      PermR107Core.Jacobi.ExactLaw v h R
                        ![PermR107Core.Jacobi.weight v x y u, PermR107Core.Jacobi.weight v y x u,
                          PermR107Core.Jacobi.weight v u x y]
                        ![x, y, u]
```

<a id="t131"></a>
### [Jacobi.root_parameters](PermR107Core/JacobiQuadrature.lean#L95)

命题 4(a) · (107-4)、(107-5) 三节点求积与再生核

```lean
@PermR107Core.Jacobi.root_parameters : ∀ {a v h R u b c : ℝ},
  0 < a →
    0 < v →
      0 < PermR107Core.Jacobi.delta v R h →
        PermR107Core.Jacobi.IsRoot a v h (PermR107Core.Jacobi.delta v R h) u →
          b = PermR107Core.Jacobi.slope a v h u →
            c = a * (2 * (u + b)) - u ^ 2 →
              0 < v - c ∧
                (2 * b + h) * v = (v - c) * u ∧ PermR107Core.Jacobi.delta v R h = (v - c) * PermR107Core.Jacobi.F v h u
```

<a id="t132"></a>
### [Jacobi.kernel_poly](PermR107Core/JacobiQuadrature.lean#L118)

命题 4(a) · (107-4)、(107-5) 三节点求积与再生核

```lean
@PermR107Core.Jacobi.kernel_poly : ∀ {v h R u b c : ℝ},
  0 < v →
    0 < PermR107Core.Jacobi.delta v R h →
      (2 * b + h) * v = (v - c) * u →
        PermR107Core.Jacobi.delta v R h = (v - c) * PermR107Core.Jacobi.F v h u →
          ∀ (x : ℝ),
            x ^ 2 + 2 * b * x - c = (v - c) * PermR107Core.Jacobi.kernel v h (PermR107Core.Jacobi.delta v R h) x u
```

## JacobiThree

<a id="t133"></a>
### [Jacobi.upper_atom_weight](PermR107Core/JacobiThree.lean#L10)

命题 4(a,b) · (107-5) 三原子最优性

```lean
@PermR107Core.Jacobi.upper_atom_weight : ∀ {v h R u b c x y : ℝ},
  0 < v →
    0 < PermR107Core.Jacobi.delta v R h →
      x + y = -2 * b →
        x * y = -c →
          0 < v - c →
            (2 * b + h) * v = (v - c) * u →
              PermR107Core.Jacobi.delta v R h = (v - c) * PermR107Core.Jacobi.F v h u →
                PermR107Core.Jacobi.weight v u x y =
                  1 / (1 + u ^ 2 / v + PermR107Core.Jacobi.F v h u ^ 2 / PermR107Core.Jacobi.delta v R h)
```

<a id="t134"></a>
### [Jacobi.exact_jacobi_extremality](PermR107Core/JacobiThree.lean#L23)

命题 4(a,b) · (107-5) 三原子最优性

```lean
@PermR107Core.Jacobi.exact_jacobi_extremality : ∀ {a v h κ R u : ℝ},
  0 < a →
    0 < v →
      0 < PermR107Core.Jacobi.delta v R h →
        PermR107Core.Jacobi.IsRoot a v h (PermR107Core.Jacobi.delta v R h) u →
          0 ≤ PermR107Core.Jacobi.slope a v h u →
            h ≤ κ →
              PermR107Core.Jacobi.slope a v h u = 0 ∨ h = min κ √(R / v) →
                PermR107Core.Jacobi.Sharp a v κ R (PermR107Core.Jacobi.opt a v h (PermR107Core.Jacobi.delta v R h) u) h
                  3
```

<a id="t135"></a>
### [Jacobi.zero_slope_extremality](PermR107Core/JacobiThree.lean#L67)

命题 4(a,b) · (107-5) 三原子最优性

```lean
@PermR107Core.Jacobi.zero_slope_extremality : ∀ {a v h κ R y : ℝ},
  0 < a →
    0 < v →
      PermR107Core.Jacobi.IsZeroRoot a v R y →
        h ≤ κ →
          PermR107Core.Jacobi.star a v y < h →
            PermR107Core.Jacobi.L v h < y →
              PermR107Core.Jacobi.Sharp a v κ R
                (PermR107Core.Jacobi.opt a v (PermR107Core.Jacobi.star a v y)
                  (PermR107Core.Jacobi.delta v R (PermR107Core.Jacobi.star a v y)) y)
                (PermR107Core.Jacobi.star a v y) 3
```

## JacobiTwo

<a id="t136"></a>
### [Jacobi.two_exact](PermR107Core/JacobiTwo.lean#L14)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.two_exact : ∀ {v h R l m : ℝ},
  0 < l →
    m < 0 →
      l + m = h →
        l * m = -v →
          PermR107Core.Jacobi.delta v R h = 0 →
            PermR107Core.Jacobi.ExactLaw v h R (PermR107Core.Jacobi.twoP l m) (PermR107Core.Jacobi.twoX l m)
```

<a id="t137"></a>
### [Jacobi.boundary_atoms](PermR107Core/JacobiTwo.lean#L41)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.boundary_atoms : ∀ {v h R : ℝ},
  0 < v →
    PermR107Core.Jacobi.delta v R h = 0 →
      PermR107Core.Jacobi.ExactLaw v h R
        (PermR107Core.Jacobi.twoP (PermR107Core.Jacobi.L v h) (h - PermR107Core.Jacobi.L v h))
        (PermR107Core.Jacobi.twoX (PermR107Core.Jacobi.L v h) (h - PermR107Core.Jacobi.L v h))
```

<a id="t138"></a>
### [Jacobi.negative_endpoint](PermR107Core/JacobiTwo.lean#L47)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.negative_endpoint : ∀ {v R : ℝ}, 0 < v → 0 ≤ R → PermR107Core.Jacobi.delta v R (-√(R / v)) = 0
```

<a id="t139"></a>
### [Jacobi.feasible_iff](PermR107Core/JacobiTwo.lean#L53)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.feasible_iff : ∀ {v κ R : ℝ},
  0 < v → 0 ≤ R → ((∃ n p x, PermR107Core.Jacobi.Feasible v κ R p x) ↔ -√(R / v) ≤ κ)
```

<a id="t140"></a>
### [Jacobi.fair_atoms](PermR107Core/JacobiTwo.lean#L61)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.fair_atoms : ∀ {v : ℝ}, 0 < v → PermR107Core.Jacobi.ExactLaw v 0 0 ![1 / 2, 1 / 2] ![-√v, √v]
```

<a id="t141"></a>
### [Jacobi.boundary_support](PermR107Core/JacobiTwo.lean#L73)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.boundary_support : ∀ {v h κ R : ℝ} {ι : Type u_1} [inst : Fintype ι] {p x : ι → ℝ},
  PermR107Core.Jacobi.Feasible v κ R p x →
    PermR107Core.Jacobi.delta v R h = 0 →
      h ≤ 0 → h = min κ √(R / v) → ∀ (i : ι), 0 < p i → PermR107Core.Jacobi.F v h (x i) = 0
```

<a id="t142"></a>
### [Jacobi.boundary_unique](PermR107Core/JacobiTwo.lean#L92)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.boundary_unique : ∀ {v h κ R : ℝ} {ι : Type u_1} [inst : Fintype ι] {p x : ι → ℝ},
  0 < v →
    PermR107Core.Jacobi.Feasible v κ R p x →
      PermR107Core.Jacobi.delta v R h = 0 →
        h ≤ 0 →
          h = min κ √(R / v) →
            ∀ (f : ℝ → ℝ),
              ∑ i, p i * f (x i) =
                ∑ i,
                  PermR107Core.Jacobi.twoP (PermR107Core.Jacobi.L v h) (h - PermR107Core.Jacobi.L v h) i *
                    f (PermR107Core.Jacobi.twoX (PermR107Core.Jacobi.L v h) (h - PermR107Core.Jacobi.L v h) i)
```

<a id="t143"></a>
### [Jacobi.boundary_nonpositive](PermR107Core/JacobiTwo.lean#L119)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.boundary_nonpositive : ∀ {a v h κ R : ℝ},
  0 < v →
    PermR107Core.Jacobi.delta v R h = 0 →
      h ≤ 0 → h = min κ √(R / v) → PermR107Core.Jacobi.Sharp a v κ R (PermR107Core.Jacobi.twoValue a v h) h 2
```

<a id="t144"></a>
### [Jacobi.boundary_positive](PermR107Core/JacobiTwo.lean#L128)

命题 4(c) · 双原子可行性、唯一性与边界最优性

```lean
@PermR107Core.Jacobi.boundary_positive : ∀ {a v h κ R : ℝ},
  0 < a →
    0 < v →
      PermR107Core.Jacobi.delta v R h = 0 →
        h = min κ √(R / v) →
          a < PermR107Core.Jacobi.L v h →
            0 ≤
                PermR107Core.Jacobi.L v h ^ 2 - 2 * a * PermR107Core.Jacobi.L v h +
                  v ^ 2 / PermR107Core.Jacobi.L v h ^ 2 →
              PermR107Core.Jacobi.Sharp a v κ R (PermR107Core.Jacobi.twoValue a v h) h 2
```

## JacobiSpectral

<a id="t145"></a>
### [Jacobi.ExactLaw.cross](PermR107Core/JacobiSpectral.lean#L19)

命题 4(a) · 3 × 3 Jacobi 正交特征基与首坐标谱测度

```lean
@PermR107Core.Jacobi.ExactLaw.cross : ∀ {v h R : ℝ} {p x : Fin 3 → ℝ},
  PermR107Core.Jacobi.ExactLaw v h R p x →
    0 < v →
      ∑ i, p i * PermR107Core.Jacobi.F v h (x i) = 0 ∧
        ∑ i, p i * x i * PermR107Core.Jacobi.F v h (x i) = 0 ∧
          ∑ i, p i * PermR107Core.Jacobi.F v h (x i) ^ 2 = PermR107Core.Jacobi.delta v R h
```

<a id="t146"></a>
### [Jacobi.basisRows_orthogonal](PermR107Core/JacobiSpectral.lean#L35)

命题 4(a) · 3 × 3 Jacobi 正交特征基与首坐标谱测度

```lean
@PermR107Core.Jacobi.basisRows_orthogonal : ∀ {v h R : ℝ} {p x : Fin 3 → ℝ},
  PermR107Core.Jacobi.ExactLaw v h R p x →
    0 < v →
      0 < PermR107Core.Jacobi.delta v R h →
        PermR107Core.Jacobi.basisRows v h (PermR107Core.Jacobi.delta v R h) p x *
            (PermR107Core.Jacobi.basisRows v h (PermR107Core.Jacobi.delta v R h) p x).transpose =
          1
```

<a id="t147"></a>
### [Jacobi.node_recurrence](PermR107Core/JacobiSpectral.lean#L78)

命题 4(a) · 3 × 3 Jacobi 正交特征基与首坐标谱测度

```lean
@PermR107Core.Jacobi.node_recurrence : ∀ {v h R u b c : ℝ},
  0 < v →
    0 < PermR107Core.Jacobi.F v h u →
      (2 * b + h) * v = (v - c) * u →
        PermR107Core.Jacobi.delta v R h = (v - c) * PermR107Core.Jacobi.F v h u →
          ∀ {z : ℝ},
            (z - u) * (z ^ 2 + 2 * b * z - c) = 0 →
              v * (z - (u - PermR107Core.Jacobi.delta v R h * u / (v * PermR107Core.Jacobi.F v h u))) *
                  PermR107Core.Jacobi.F v h z =
                PermR107Core.Jacobi.delta v R h * z
```

<a id="t148"></a>
### [Jacobi.eigenbasis](PermR107Core/JacobiSpectral.lean#L88)

命题 4(a) · 3 × 3 Jacobi 正交特征基与首坐标谱测度

```lean
@PermR107Core.Jacobi.eigenbasis : ∀ {v h R u b c : ℝ} {x : Fin 3 → ℝ},
  0 < v →
    0 < PermR107Core.Jacobi.delta v R h →
      0 < PermR107Core.Jacobi.F v h u →
        (2 * b + h) * v = (v - c) * u →
          PermR107Core.Jacobi.delta v R h = (v - c) * PermR107Core.Jacobi.F v h u →
            (∀ (i : Fin 3), (x i - u) * (x i ^ 2 + 2 * b * x i - c) = 0) →
              ∀ (p : Fin 3 → ℝ),
                PermR107Core.Jacobi.jacobiMatrix v h (PermR107Core.Jacobi.delta v R h) u *
                    PermR107Core.Jacobi.basisRows v h (PermR107Core.Jacobi.delta v R h) p x =
                  PermR107Core.Jacobi.basisRows v h (PermR107Core.Jacobi.delta v R h) p x * Matrix.diagonal x
```

<a id="t149"></a>
### [Jacobi.spectral_law](PermR107Core/JacobiSpectral.lean#L125)

命题 4(a) · 3 × 3 Jacobi 正交特征基与首坐标谱测度

```lean
@PermR107Core.Jacobi.spectral_law : ∀ {v h R u b c : ℝ} {p x : Fin 3 → ℝ},
  0 < v →
    0 < PermR107Core.Jacobi.delta v R h →
      0 < PermR107Core.Jacobi.F v h u →
        (2 * b + h) * v = (v - c) * u →
          PermR107Core.Jacobi.delta v R h = (v - c) * PermR107Core.Jacobi.F v h u →
            (∀ (i : Fin 3), (x i - u) * (x i ^ 2 + 2 * b * x i - c) = 0) →
              PermR107Core.Jacobi.ExactLaw v h R p x →
                PermR107Core.Jacobi.SpectralLaw v h (PermR107Core.Jacobi.delta v R h) u p x
```

<a id="t150"></a>
### [Jacobi.spectral_attainment](PermR107Core/JacobiSpectral.lean#L137)

命题 4(a) · 3 × 3 Jacobi 正交特征基与首坐标谱测度

```lean
@PermR107Core.Jacobi.spectral_attainment : ∀ {v h R u a : ℝ},
  0 < a →
    0 < v →
      0 < PermR107Core.Jacobi.delta v R h →
        PermR107Core.Jacobi.IsRoot a v h (PermR107Core.Jacobi.delta v R h) u →
          ∃ p x,
            PermR107Core.Jacobi.ExactLaw v h R p x ∧
              PermR107Core.Jacobi.SpectralLaw v h (PermR107Core.Jacobi.delta v R h) u p x ∧
                x 2 = u ∧
                  x 0 < x 1 ∧
                    x 1 < a ∧
                      p 2 = 1 / (1 + u ^ 2 / v + PermR107Core.Jacobi.F v h u ^ 2 / PermR107Core.Jacobi.delta v R h) ∧
                        PermR107Core.Jacobi.value a p x =
                          PermR107Core.Jacobi.opt a v h (PermR107Core.Jacobi.delta v R h) u
```

## JacobiMeasure

<a id="t151"></a>
### [Jacobi.integrable_atoms](PermR107Core/JacobiMeasure.lean#L30)

命题 4 · 从有限原子到 Borel 概率律

```lean
@PermR107Core.Jacobi.integrable_atoms : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) (f : ℝ → ℝ),
  MeasureTheory.Integrable f (PermR107Core.Jacobi.atoms p x)
```

<a id="t152"></a>
### [Jacobi.integral_atoms](PermR107Core/JacobiMeasure.lean#L35)

命题 4 · 从有限原子到 Borel 概率律

```lean
@PermR107Core.Jacobi.integral_atoms : ∀ {ι : Type u_1} [inst : Fintype ι] {p : ι → ℝ},
  (∀ (i : ι), 0 ≤ p i) → ∀ (x : ι → ℝ) (f : ℝ → ℝ), ∫ (y : ℝ), f y ∂PermR107Core.Jacobi.atoms p x = ∑ i, p i * f (x i)
```

<a id="t153"></a>
### [Jacobi.Feasible.measure](PermR107Core/JacobiMeasure.lean#L43)

命题 4 · 从有限原子到 Borel 概率律

```lean
@PermR107Core.Jacobi.Feasible.measure : ∀ {ι : Type u_1} [inst : Fintype ι] {v κ R : ℝ} {p x : ι → ℝ},
  PermR107Core.Jacobi.Feasible v κ R p x → PermR107Core.Jacobi.Moments v κ R (PermR107Core.Jacobi.atoms p x)
```

<a id="t154"></a>
### [Jacobi.Moments.quadratic](PermR107Core/JacobiMeasure.lean#L55)

命题 4 · 任意概率律的矩条件及可行性

```lean
@PermR107Core.Jacobi.Moments.quadratic : ∀ {v κ R : ℝ} {μ : MeasureTheory.Measure ℝ},
  PermR107Core.Jacobi.Moments v κ R μ →
    ∀ (b c : ℝ),
      MeasureTheory.Integrable (fun x => (x ^ 2 + 2 * b * x - c) ^ 2) μ ∧
        ∫ (x : ℝ), (x ^ 2 + 2 * b * x - c) ^ 2 ∂μ =
          ∫ (x : ℝ), x ^ 4 ∂μ + 4 * b * ∫ (x : ℝ), x ^ 3 ∂μ + (4 * b ^ 2 - 2 * c) * v + c ^ 2
```

<a id="t155"></a>
### [Jacobi.Moments.residual](PermR107Core/JacobiMeasure.lean#L79)

命题 4 · 任意概率律的矩条件及可行性

```lean
@PermR107Core.Jacobi.Moments.residual : ∀ {v κ R : ℝ} {μ : MeasureTheory.Measure ℝ},
  PermR107Core.Jacobi.Moments v κ R μ →
    ∀ (h : ℝ),
      MeasureTheory.Integrable (fun x => PermR107Core.Jacobi.F v h x ^ 2) μ ∧
        ∫ (x : ℝ), PermR107Core.Jacobi.F v h x ^ 2 ∂μ =
          ∫ (x : ℝ), x ^ 4 ∂μ - v ^ 2 + h ^ 2 * v - 2 * h * ∫ (x : ℝ), x ^ 3 ∂μ
```

<a id="t156"></a>
### [Jacobi.Moments.skew](PermR107Core/JacobiMeasure.lean#L89)

命题 4 · 任意概率律的矩条件及可行性

```lean
@PermR107Core.Jacobi.Moments.skew : ∀ {v κ R : ℝ} {μ : MeasureTheory.Measure ℝ},
  PermR107Core.Jacobi.Moments v κ R μ → 0 < v → -√(R / v) ≤ κ ∧ ∫ (x : ℝ), x ^ 3 ∂μ ≤ √(R / v) * v
```

<a id="t157"></a>
### [Jacobi.measure_feasible_iff](PermR107Core/JacobiMeasure.lean#L106)

命题 4 · 任意概率律的矩条件及可行性

```lean
@PermR107Core.Jacobi.measure_feasible_iff : ∀ {v κ R : ℝ},
  0 < v → 0 ≤ R → ((∃ μ, PermR107Core.Jacobi.Moments v κ R μ) ↔ -√(R / v) ≤ κ)
```

<a id="t158"></a>
### [Jacobi.Moments.boundary_support](PermR107Core/JacobiMeasure.lean#L114)

命题 4 · 边界刚性及一般概率律的最大值

```lean
@PermR107Core.Jacobi.Moments.boundary_support : ∀ {v h κ R : ℝ} {μ : MeasureTheory.Measure ℝ},
  PermR107Core.Jacobi.Moments v κ R μ →
    PermR107Core.Jacobi.delta v R h = 0 → h ≤ 0 → h = min κ √(R / v) → ∀ᵐ (x : ℝ) ∂μ, PermR107Core.Jacobi.F v h x = 0
```

<a id="t159"></a>
### [Jacobi.Moments.boundary_unique](PermR107Core/JacobiMeasure.lean#L132)

命题 4 · 边界刚性及一般概率律的最大值

```lean
@PermR107Core.Jacobi.Moments.boundary_unique : ∀ {v h κ R : ℝ} {μ : MeasureTheory.Measure ℝ},
  0 < v →
    PermR107Core.Jacobi.Moments v κ R μ →
      PermR107Core.Jacobi.delta v R h = 0 →
        h ≤ 0 →
          h = min κ √(R / v) →
            ∀ (f : ℝ → ℝ),
              ∫ (x : ℝ), f x ∂μ =
                ∑ i,
                  PermR107Core.Jacobi.twoP (PermR107Core.Jacobi.L v h) (h - PermR107Core.Jacobi.L v h) i *
                    f (PermR107Core.Jacobi.twoX (PermR107Core.Jacobi.L v h) (h - PermR107Core.Jacobi.L v h) i)
```

<a id="t160"></a>
### [Jacobi.Moments.tangent_upper](PermR107Core/JacobiMeasure.lean#L162)

命题 4 · 边界刚性及一般概率律的最大值

```lean
@PermR107Core.Jacobi.Moments.tangent_upper : ∀ {ι : Type u_1} [inst : Fintype ι] {a v h κ R u b c : ℝ}
  {μ : MeasureTheory.Measure ℝ} {p x : ι → ℝ},
  0 < v →
    PermR107Core.Jacobi.Moments v κ R μ →
      PermR107Core.Jacobi.ExactLaw v h R p x →
        0 ≤ b →
          0 < 2 * (u + b) →
            c = a * (2 * (u + b)) - u ^ 2 →
              b = 0 ∨ h = min κ √(R / v) →
                (∀ (i : ι), (x i ^ 2 + 2 * b * x i - c) ^ 2 = max (x i - a) 0 ^ 2 * (2 * (u + b)) ^ 2) →
                  ∫ (x : ℝ), max (x - a) 0 ^ 2 ∂μ ≤ PermR107Core.Jacobi.value a p x
```

<a id="t161"></a>
### [Jacobi.Sharp.measure_maximum](PermR107Core/JacobiMeasure.lean#L185)

命题 4 · 边界刚性及一般概率律的最大值

```lean
@PermR107Core.Jacobi.Sharp.measure_maximum : ∀ {a v h κ R T : ℝ} {n : ℕ},
  PermR107Core.Jacobi.Sharp a v κ R T h n →
    0 < v → IsGreatest {z | ∃ μ, PermR107Core.Jacobi.Moments v κ R μ ∧ z = PermR107Core.Jacobi.pay a μ} T
```

## Jacobi

<a id="t162"></a>
### [Jacobi.three_opt](PermR107Core/Jacobi.lean#L32)

命题 4(a–c) · (107-4)、(107-5) 全分支合并

```lean
@PermR107Core.Jacobi.three_opt : ∀ {a v h κ R u : ℝ},
  0 < a →
    0 < v →
      0 < PermR107Core.Jacobi.delta v R h →
        PermR107Core.Jacobi.IsRoot a v h (PermR107Core.Jacobi.delta v R h) u →
          0 ≤ PermR107Core.Jacobi.slope a v h u →
            h ≤ κ →
              PermR107Core.Jacobi.slope a v h u = 0 ∨ h = min κ √(R / v) → PermR107Core.Jacobi.ThreeOpt a v κ R h u
```

<a id="t163"></a>
### [Jacobi.slack_opt](PermR107Core/Jacobi.lean#L43)

命题 4(a–c) · (107-4)、(107-5) 全分支合并

```lean
@PermR107Core.Jacobi.slack_opt : ∀ {a v h κ R : ℝ},
  0 < a →
    0 < v →
      0 < R →
        h ≤ κ →
          (∀ (y : ℝ),
              PermR107Core.Jacobi.IsZeroRoot a v R y →
                0 < PermR107Core.Jacobi.star a v y ∧
                  PermR107Core.Jacobi.star a v y < h ∧ PermR107Core.Jacobi.L v h < y) →
            PermR107Core.Jacobi.SlackOpt a v κ R h
```

<a id="t164"></a>
### [Jacobi.delta_nonneg](PermR107Core/Jacobi.lean#L51)

命题 4(a–c) · (107-4)、(107-5) 全分支合并

```lean
@PermR107Core.Jacobi.delta_nonneg : ∀ {v h κ R : ℝ},
  0 < v → 0 ≤ R → -√(R / v) ≤ κ → h = min κ √(R / v) → 0 ≤ PermR107Core.Jacobi.delta v R h
```

<a id="t165"></a>
### [Jacobi.proposition_four](PermR107Core/Jacobi.lean#L61)

命题 4(a–c) · (107-4)、(107-5) 全分支合并

```lean
@PermR107Core.Jacobi.proposition_four : ∀ {a v κ R : ℝ},
  0 < a →
    0 < v →
      0 ≤ R →
        -√(R / v) ≤ κ →
          have h := min κ √(R / v);
          (0 < PermR107Core.Jacobi.delta v R h ∧
              ∃ u,
                PermR107Core.Jacobi.IsRoot a v h (PermR107Core.Jacobi.delta v R h) u ∧
                  (PermR107Core.Jacobi.ThreeOpt a v κ R h u ∨
                    PermR107Core.Jacobi.slope a v h u < 0 ∧ PermR107Core.Jacobi.SlackOpt a v κ R h)) ∨
            PermR107Core.Jacobi.delta v R h = 0 ∧
              (h ≤ 0 ∧ PermR107Core.Jacobi.TwoOpt a v κ R h ∨
                0 < h ∧
                    a < PermR107Core.Jacobi.L v h ∧
                      0 ≤
                          PermR107Core.Jacobi.L v h ^ 2 - 2 * a * PermR107Core.Jacobi.L v h +
                            v ^ 2 / PermR107Core.Jacobi.L v h ^ 2 ∧
                        PermR107Core.Jacobi.TwoOpt a v κ R h ∨
                  0 < h ∧
                    ¬(a < PermR107Core.Jacobi.L v h ∧
                          0 ≤
                            PermR107Core.Jacobi.L v h ^ 2 - 2 * a * PermR107Core.Jacobi.L v h +
                              v ^ 2 / PermR107Core.Jacobi.L v h ^ 2) ∧
                      PermR107Core.Jacobi.SlackOpt a v κ R h)
```

<a id="t166"></a>
### [Jacobi.jacobi_maximum_6_625](PermR107Core/Jacobi.lean#L93)

命题 4 · anti_bug 两个精确实数最大值

```lean
PermR107Core.Jacobi.jacobi_maximum_6_625 : IsGreatest
  (PermR107Core.Jacobi.objectives (4 / 25) (1 / 25) (1 / 5) (2 / 625)) (6 / 625)
```

<a id="t167"></a>
### [Jacobi.jacobi_maximum_73_64](PermR107Core/Jacobi.lean#L108)

命题 4 · anti_bug 两个精确实数最大值

```lean
PermR107Core.Jacobi.jacobi_maximum_73_64 : IsGreatest (PermR107Core.Jacobi.objectives (73 / 64) 1 1 (21 / 16))
    (385 / 4096) ∧
  PermR107Core.Jacobi.ThreeOpt (73 / 64) 1 1 (21 / 16) (7 / 8) 2 ∧ PermR107Core.Jacobi.slope (73 / 64) 1 (7 / 8) 2 = 0
```

## SafeTruncation

<a id="t168"></a>
### [trace_function_sq](PermR107Core/SafeTruncation.lean#L18)

命题 3 · Hermitian 矩阵归一化迹版 (107-1)、(107-2)

```lean
@PermR107Core.trace_function_sq : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) (f : ℝ → ℝ),
  PermR107Core.Shift.τ (cfc f X ^ 2) = ∑ i, 1 / ↑(Fintype.card ι) * f (hX.eigenvalues i) ^ 2
```

<a id="t169"></a>
### [safe_quadratic_matrix](PermR107Core/SafeTruncation.lean#L24)

命题 3 · Hermitian 矩阵归一化迹版 (107-1)、(107-2)

```lean
@PermR107Core.safe_quadratic_matrix : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [Nonempty ι] [inst_3 : RCLike 𝕜] {X : Matrix ι ι 𝕜},
  X.IsHermitian →
    ∀ {a b c κ v R : ℝ},
      PermR107Core.Shift.τ X = 0 →
        PermR107Core.Shift.τ (X ^ 2) = v →
          PermR107Core.Shift.τ (X ^ 3) ≤ κ * v →
            PermR107Core.Shift.τ (X ^ 4) - v ^ 2 ≤ R →
              0 < a →
                0 ≤ b →
                  0 < a ^ 2 + 2 * a * b - c →
                    have u := a + √(a ^ 2 + 2 * a * b - c);
                    have t := PermR107Core.Shift.τ (cfc (fun x => x ^ 2 + 2 * b * x - c) X ^ 2) / (2 * (u + b)) ^ 2;
                    PermR107Core.Shift.τ (cfc (fun x => max (x - a) 0) X ^ 2) ≤ t ∧
                      t ≤ (R + (v - c) ^ 2 + 4 * b ^ 2 * v + 4 * b * κ * v) / (4 * (u + b) ^ 2)
```

<a id="t170"></a>
### [safe_quadratic_four_matrix](PermR107Core/SafeTruncation.lean#L43)

命题 3 · Hermitian 矩阵归一化迹版 (107-1)、(107-2)

```lean
@PermR107Core.safe_quadratic_four_matrix : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [Nonempty ι] [inst_3 : RCLike 𝕜] {X : Matrix ι ι 𝕜},
  X.IsHermitian →
    ∀ {a κ v R : ℝ},
      PermR107Core.Shift.τ X = 0 →
        PermR107Core.Shift.τ (X ^ 2) = v →
          PermR107Core.Shift.τ (X ^ 3) ≤ κ * v →
            PermR107Core.Shift.τ (X ^ 4) - v ^ 2 ≤ R →
              1 / 16 ≤ a →
                0 ≤ v →
                  PermR107Core.Shift.τ (cfc (fun x => max (x - a) 0) X ^ 2) ≤
                    (R + v ^ 2 / 4 + 64 * v ^ 3 + 16 * κ * v ^ 2) / (4 * PermR107Core.D4 a v ^ 2)
```

<a id="t171"></a>
### [dual_sum](PermR107Core/SafeTruncation.lean#L63)

§5 · (32c) 同一测试的对偶内积、中心化和收费

```lean
@PermR107Core.dual_sum : ∀ {ι : Type u_1} [inst : Fintype ι] {r : ℝ},
  0 < r →
    ∀ (x z d j : ι → ℝ),
      ∑ i, (x i * d i + z i * j i) ≤
        √(∑ i, PermR107Core.dualNormSq r (x i) (z i)) * √(∑ i, PermR107Core.pairNormSq r (d i) (j i))
```

<a id="t172"></a>
### [centered_pair_test](PermR107Core/SafeTruncation.lean#L79)

§5 · (32c) 同一测试的对偶内积、中心化和收费

```lean
@PermR107Core.centered_pair_test : ∀ {ι : Type u_1} [inst : Fintype ι] {r y : ℝ},
  0 < r →
    r ≤ 1 →
      ∀ (e ρ s t d j : ι → ℝ),
        ∑ i, e i ^ 2 = 1 →
          (∀ (i : ι), s i ∈ Set.Icc 0 1) →
            (∀ (i : ι), t i ∈ Set.Icc 0 1) →
              ∑ i, ρ i ^ 2 = y →
                ∑ i, e i * (t i * ρ i) = y →
                  ∑ i, e i * d i = 0 →
                    ∑ i, e i * j i = 0 →
                      0 ≤ y - y ^ 2 / PermR107Core.L22 r ∧
                        ∑ i, (s i * ρ i * d i + t i * ρ i * j i) ≤
                          √(y - y ^ 2 / PermR107Core.L22 r) * √(∑ i, PermR107Core.pairNormSq r (d i) (j i))
```

<a id="t173"></a>
### [paired_test_charge](PermR107Core/SafeTruncation.lean#L110)

§5 · (32c) 同一测试的对偶内积、中心化和收费

```lean
@PermR107Core.paired_test_charge : ∀ {ι : Type u_1} [inst : Fintype ι] {r y l b E δ ℓ Ω : ℝ},
  0 < r →
    r ≤ 1 →
      ∀ (e ρ s t d j : ι → ℝ),
        ∑ i, e i ^ 2 = 1 →
          (∀ (i : ι), s i ∈ Set.Icc 0 1) →
            (∀ (i : ι), t i ∈ Set.Icc 0 1) →
              ∑ i, ρ i ^ 2 = y →
                ∑ i, e i * (t i * ρ i) = y →
                  ∑ i, e i * d i = 0 →
                    ∑ i, e i * j i = 0 →
                      0 ≤ l →
                        0 < b →
                          0 ≤ E →
                            ∑ i, d i ^ 2 ≤ δ ^ 2 →
                              ∑ i, j i ^ 2 ≤ l ^ 2 * ℓ ^ 2 →
                                ∑ i, d i * j i ≤ l * Ω →
                                  have A :=
                                    l *
                                      √(PermR107Core.L11 r * δ ^ 2 + 2 * PermR107Core.L12 r * l * Ω +
                                          PermR107Core.L22 r * l ^ 2 * ℓ ^ 2);
                                  l * ∑ i, (s i * ρ i * d i + t i * ρ i * j i) + E * √y - b * y ≤
                                    PermR107Core.charge (A + E) b (A / (A + E) / PermR107Core.L22 r)
```

<a id="t174"></a>
### [pairMatrix_posDef](PermR107Core/SafeTruncation.lean#L148)

§5 · (32c) 正定性与矩阵半正定序

```lean
@PermR107Core.pairMatrix_posDef : ∀ {r : ℝ}, 0 < r → (PermR107Core.pairMatrix r).PosDef
```

<a id="t175"></a>
### [paired_loewner](PermR107Core/SafeTruncation.lean#L166)

§5 · (32c) 正定性与矩阵半正定序

```lean
@PermR107Core.paired_loewner : ∀ {r : ℝ},
  0 < r →
    r ≤ 1 → ∀ (v : Fin 2 → ℝ), (∀ (i : Fin 2), v i ∈ Set.Icc 0 1) → Matrix.vecMulVec v v ≤ PermR107Core.pairMatrix r
```

## SpectralShiftAndCoupling

<a id="t176"></a>
### [Shift.cutoff_gt_one](PermR107Core/SpectralShiftAndCoupling.lean#L25)

附录 B · 引理 7 (H) 标量与非交换压缩

```lean
@PermR107Core.Shift.cutoff_gt_one : ∀ {l g w : ℝ}, 1 < l → g < w → w < (1 + l) * g → 1 < PermR107Core.Shift.cutoff l g w
```

<a id="t177"></a>
### [Shift.rem_nonneg](PermR107Core/SpectralShiftAndCoupling.lean#L32)

附录 B · 引理 7 (H) 标量与非交换压缩

```lean
@PermR107Core.Shift.rem_nonneg : ∀ {l g w b : ℝ}, 0 ≤ b → 0 ≤ PermR107Core.Shift.rem l g w b
```

<a id="t178"></a>
### [Shift.clipped](PermR107Core/SpectralShiftAndCoupling.lean#L39)

附录 B · 引理 7 (H) 标量与非交换压缩

```lean
@PermR107Core.Shift.clipped : ∀ {l b : ℝ},
  1 < l →
    0 ≤ b →
      0 ≤ PermR107Core.Shift.G l b ∧
        PermR107Core.Shift.G l b ≤ 1 ∧
          0 ≤ PermR107Core.Shift.U l b ∧
            PermR107Core.Shift.U l b ≤ 1 ∧
              (1 - PermR107Core.Shift.G l b) * PermR107Core.Shift.U l b = 1 - PermR107Core.Shift.G l b
```

<a id="t179"></a>
### [Shift.noncommutative_spectral_shift](PermR107Core/SpectralShiftAndCoupling.lean#L58)

附录 B · 引理 7 (H) 标量与非交换压缩

```lean
@PermR107Core.Shift.noncommutative_spectral_shift : ∀ {l g w b : ℝ},
  1 < l →
    l ≤ 2 →
      0 < g →
        0 ≤ w →
          (g < w → w < (1 + l) * g) →
            0 ≤ b → PermR107Core.Shift.shiftLeft l g w b ≤ PermR107Core.Shift.shiftRight l g w b
```

<a id="t180"></a>
### [Shift.shift_cfc](PermR107Core/SpectralShiftAndCoupling.lean#L117)

附录 B · 引理 7 (H) 标量与非交换压缩

```lean
@PermR107Core.Shift.shift_cfc : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {l g w σ : ℝ},
  1 < l →
    l ≤ 2 →
      0 < g →
        0 ≤ w →
          w ≤ σ →
            (g < w → w < (1 + l) * g) →
              ∀ {B : Matrix ι ι 𝕜},
                B.PosSemidef →
                  ∀ (T : Matrix ι ι 𝕜),
                    T * cfc (PermR107Core.Shift.shiftLeft l g w) B * T.conjTranspose ≤
                      T * cfc (PermR107Core.Shift.shiftRight l g w) B * T.conjTranspose
```

<a id="t181"></a>
### [Shift.trace_spectral_power](PermR107Core/SpectralShiftAndCoupling.lean#L134)

附录 B · (107-8) 四阶迹耦合

```lean
@PermR107Core.Shift.trace_spectral_power : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) (k : ℕ),
  RCLike.re (H ^ k).trace = ∑ i, hH.eigenvalues i ^ k
```

<a id="t182"></a>
### [Shift.fourth_trace_coupling](PermR107Core/SpectralShiftAndCoupling.lean#L142)

附录 B · (107-8) 四阶迹耦合

```lean
@PermR107Core.Shift.fourth_trace_coupling : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {H : Matrix ι ι 𝕜},
  H.IsHermitian →
    ∀ {θ L : ℝ},
      (algebraMap ℝ (Matrix ι ι 𝕜)) (-θ) ≤ H →
        H ≤ (algebraMap ℝ (Matrix ι ι 𝕜)) L →
          RCLike.re (H ^ 4).trace ≤ (L - θ) * RCLike.re (H ^ 3).trace + L * θ * RCLike.re (H ^ 2).trace
```

<a id="t183"></a>
### [Shift.couple_walks](PermR107Core/SpectralShiftAndCoupling.lean#L157)

附录 B · (107-7) 输入至 (107-9)

```lean
@PermR107Core.Shift.couple_walks : ∀ {p q g θ L C T F Z v m₃ m₄ : ℝ},
  0 < p →
    0 ≤ q →
      Z ≤ 0 →
        F ≤ (L - θ) * T + L * θ * C →
          v = p * g ^ 2 * C →
            m₃ = -p * g ^ 3 * T →
              m₄ = g ^ 4 * (3 * q * C ^ 2 + (p + 2 * q) * F + 8 * q * Z) →
                m₄ - v ^ 2 ≤
                  (3 * q / p ^ 2 - 1) * v ^ 2 + (1 + 2 * q / p) * g ^ 2 * L * θ * v - (1 + 2 * q / p) * g * (L - θ) * m₃
```

<a id="t184"></a>
### [Shift.coupled_truncation](PermR107Core/SpectralShiftAndCoupling.lean#L175)

附录 B · (107-7) 输入至 (107-9)

```lean
@PermR107Core.Shift.coupled_truncation : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) {v A γ β κ b c : ℝ},
  ∑ i, p i = 1 →
    ∑ i, p i * x i = 0 →
      ∑ i, p i * x i ^ 2 = v →
        ∑ i, p i * x i ^ 3 ≤ κ * v →
          ∑ i, p i * x i ^ 4 - v ^ 2 ≤ A * v ^ 2 + γ * v - β * ∑ i, p i * x i ^ 3 →
            β ≤ 4 * b →
              ∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2 ≤
                A * v ^ 2 + (v - c) ^ 2 + (γ + 4 * b ^ 2 + (4 * b - β) * κ) * v
```

<a id="t185"></a>
### [Shift.tail_secant](PermR107Core/SpectralShiftAndCoupling.lean#L194)

引理 7 · (I) 两种余项估计

```lean
@PermR107Core.Shift.tail_secant : ∀ {δ b H c z : ℝ},
  0 ≤ δ → 0 < H → c < H → (H < b → b - c ≤ z) → δ * max (b - H) 0 / b ≤ δ / (4 * H * (H - c)) * z ^ 2
```

<a id="t186"></a>
### [Shift.weighted_square_sum](PermR107Core/SpectralShiftAndCoupling.lean#L213)

引理 7 · (I) 两种余项估计

```lean
@PermR107Core.Shift.weighted_square_sum : ∀ {ι : Type u_1} [inst : Fintype ι] {p z t : ι → ℝ},
  (∀ (i : ι), 0 ≤ p i) →
    ∀ {u v : ℝ},
      0 ≤ u → 0 ≤ v → ∑ i, p i * z i ^ 2 ≤ u ^ 2 → ∑ i, p i * t i ^ 2 ≤ v ^ 2 → ∑ i, p i * (z i + t i) ^ 2 ≤ (u + v) ^ 2
```

<a id="t187"></a>
### [Shift.remainder_trace](PermR107Core/SpectralShiftAndCoupling.lean#L239)

引理 7 · (I) 两种余项估计

```lean
@PermR107Core.Shift.remainder_trace : ∀ {ι : Type u_1} [inst : Fintype ι] {l g w v ν F : ℝ},
  1 < l →
    g < w →
      w < (1 + l) * g →
        0 ≤ ν →
          ∀ (p b x : ι → ℝ),
            (∀ (i : ι), 0 ≤ p i) →
              ∑ i, p i * (b i - 1) ^ 2 ≤ v + ν ^ 2 →
                ∑ i, p i * (b i - 1 + x i) ^ 2 ≤ ν ^ 2 →
                  ∑ i, p i * x i ^ 4 ≤ F →
                    have H := PermR107Core.Shift.cutoff l g w;
                    ∑ i, p i * PermR107Core.Shift.rem l g w (b i) ≤
                      (w - g) / (4 * H * (H - 1)) * min (v + ν ^ 2) (2 * (ν + √F / (2 * (H - 1))) ^ 2)
```

<a id="t188"></a>
### [Shift.two_mean_centering](PermR107Core/SpectralShiftAndCoupling.lean#L301)

Segment 5 · (K) 双均值与正部平方扣减

```lean
@PermR107Core.Shift.two_mean_centering : ∀ {ι : Type u_1} [inst : Fintype ι] {l η : ℝ},
  1 < l →
    ∀ (p q b : ι → ℝ),
      (∀ (i : ι), 0 ≤ p i) →
        (∀ (i : ι), q i ∈ Set.Icc 0 1) →
          (∀ (i : ι), 0 ≤ b i) →
            ∑ i, p i * (1 - PermR107Core.Shift.G l (b i)) ^ 2 ≤ η →
              have y := ∑ i, p i * q i * PermR107Core.Shift.U l (b i) ^ 2;
              have y₁ := ∑ i, p i * q i * PermR107Core.Shift.G l (b i) * PermR107Core.Shift.U l (b i);
              have z := ∑ i, p i * q i * (1 - PermR107Core.Shift.G l (b i));
              y - z ≤ y₁ ∧ y - √(y * η) ≤ y - z
```

<a id="t189"></a>
### [Shift.positive_part_refund](PermR107Core/SpectralShiftAndCoupling.lean#L335)

Segment 5 · (K) 双均值与正部平方扣减

```lean
@PermR107Core.Shift.positive_part_refund : ∀ {A B u : ℝ},
  0 ≤ A → 0 ≤ B → 0 < u → u < 1 → u * A ^ 2 - u * B ^ 2 / (1 - u) ≤ max (A - B) 0 ^ 2
```

<a id="t190"></a>
### [Shift.centered_norm_refund](PermR107Core/SpectralShiftAndCoupling.lean#L348)

Segment 5 · (K) 双均值与正部平方扣减

```lean
@PermR107Core.Shift.centered_norm_refund : ∀ {y y₁ η offset a t u r : ℝ},
  0 ≤ y →
    0 ≤ η →
      0 ≤ a →
        0 ≤ t →
          0 < u →
            u < 1 →
              y - offset = a * y →
                y - √(y * η) ≤ y₁ →
                  y - r * y ^ 2 - t * (y₁ - offset) ^ 2 ≤ (1 + t * u / (1 - u) * η) * y - (r + t * u * a ^ 2) * y ^ 2
```

<a id="t191"></a>
### [Shift.shifted_threshold](PermR107Core/SpectralShiftAndCoupling.lean#L367)

Segment 5 · 移位阈值

```lean
@PermR107Core.Shift.shifted_threshold : ∀ {l w s b : ℝ},
  0 ≤ w →
    l * b ≤ 1 →
      have z := 1 - PermR107Core.Shift.G l b;
      z ^ 2 + w * PermR107Core.Shift.G l b * PermR107Core.Shift.W l b * (b - 1) - s ≤
        -s - (l - 1) * w + (1 + w) * max (z - PermR107Core.Shift.shiftHeight l w) 0 ^ 2
```

<a id="t192"></a>
### [Shift.shifted_threshold_identity](PermR107Core/SpectralShiftAndCoupling.lean#L389)

Segment 5 · 移位阈值

```lean
@PermR107Core.Shift.shifted_threshold_identity : ∀ {l w b : ℝ},
  1 < l →
    l * b ≤ 1 →
      max (1 - PermR107Core.Shift.G l b - PermR107Core.Shift.shiftHeight l w) 0 =
        l * max (1 - b - (1 - 1 / l + PermR107Core.Shift.shiftHeight l w / l)) 0
```

<a id="t193"></a>
### [Shift.maximize_quadratic](PermR107Core/SpectralShiftAndCoupling.lean#L402)

Segment 5 · (M) 加权最大化与舍入

```lean
@PermR107Core.Shift.maximize_quadratic : ∀ {p A B y z : ℝ},
  0 < p → 0 ≤ A → 0 ≤ B → 0 ≤ y → z ^ 2 ≤ A ^ 2 * y - A * B * y ^ 2 → z - p * y ≤ A ^ 2 / (2 * (p + √(p ^ 2 + A * B)))
```

<a id="t194"></a>
### [Shift.weighted_maximization](PermR107Core/SpectralShiftAndCoupling.lean#L420)

Segment 5 · (M) 加权最大化与舍入

```lean
@PermR107Core.Shift.weighted_maximization : ∀ {p y A₀ A₁ χ₀ χ₁ : ℝ},
  0 < p →
    y ∈ Set.Icc 0 1 →
      0 ≤ A₀ →
        0 ≤ A₁ →
          χ₀ ∈ Set.Icc 0 1 →
            χ₁ ∈ Set.Icc 0 1 →
              A₀ * √(y - χ₀ * y ^ 2) + A₁ * √(y - χ₁ * y ^ 2) - p * y ≤
                (A₀ + A₁) ^ 2 / (2 * (p + √(p ^ 2 + (A₀ + A₁) * (A₀ * χ₀ + A₁ * χ₁))))
```

<a id="t195"></a>
### [Shift.rounded_weight](PermR107Core/SpectralShiftAndCoupling.lean#L437)

Segment 5 · (M) 加权最大化与舍入

```lean
@PermR107Core.Shift.rounded_weight : ∀ {C d h A y : ℝ},
  0 ≤ C → 0 < d → C * √d ≤ A → C * √(d * y - h * y ^ 2) ≤ A * √(y - h / d * y ^ 2)
```

<a id="t196"></a>
### [Shift.weighted_maximization_full](PermR107Core/SpectralShiftAndCoupling.lean#L444)

Segment 5 · (M) 加权最大化与舍入

```lean
@PermR107Core.Shift.weighted_maximization_full : ∀ {p y A₀ A₁ d₀ d₁ h₀ h₁ C₀ C₁ : ℝ},
  0 < p →
    y ∈ Set.Icc 0 1 →
      0 ≤ C₀ →
        0 ≤ C₁ →
          0 < d₀ →
            0 < d₁ →
              C₀ * √d₀ ≤ A₀ →
                C₁ * √d₁ ≤ A₁ →
                  h₀ / d₀ ∈ Set.Icc 0 1 →
                    h₁ / d₁ ∈ Set.Icc 0 1 →
                      C₀ * √(d₀ * y - h₀ * y ^ 2) + C₁ * √(d₁ * y - h₁ * y ^ 2) - p * y ≤
                        (A₀ + A₁) ^ 2 / (2 * (p + √(p ^ 2 + (A₀ + A₁) * (A₀ * (h₀ / d₀) + A₁ * (h₁ / d₁)))))
```

<a id="t197"></a>
### [Shift.skewness_one](PermR107Core/SpectralShiftAndCoupling.lean#L461)

§6 · (skew1)

```lean
@PermR107Core.Shift.skewness_one : ∀ {ι : Type u_1} [inst : Fintype ι] {n θ C : ℝ} (x : ι → ℝ),
  ↑(Fintype.card ι) = n →
    0 < n →
      0 < θ → 0 < C → (∀ (i : ι), -θ ≤ x i) → ∑ i, x i = 0 → ∑ i, x i ^ 2 = C → (-∑ i, x i ^ 3) / C ≤ θ - C / (n * θ)
```

<a id="t198"></a>
### [Shift.skewness_one_matrix](PermR107Core/SpectralShiftAndCoupling.lean#L477)

§6 · (skew1)

```lean
@PermR107Core.Shift.skewness_one_matrix : ∀ {ι : Type u_1} [inst : Fintype ι] {𝕜 : Type u_2} [inst_1 : RCLike 𝕜]
  [inst_2 : DecidableEq ι] [Nonempty ι] {H : Matrix ι ι 𝕜},
  H.IsHermitian →
    ∀ {θ : ℝ},
      0 < θ →
        (algebraMap ℝ (Matrix ι ι 𝕜)) (-θ) ≤ H →
          H.trace = 0 →
            0 < RCLike.re (H ^ 2).trace →
              -RCLike.re (H ^ 3).trace / RCLike.re (H ^ 2).trace ≤ θ - RCLike.re (H ^ 2).trace / (↑(Fintype.card ι) * θ)
```

<a id="t199"></a>
### [Shift.SymSquare.rows](PermR107Core/SpectralShiftAndCoupling.lean#L514)

§6 · 对称平方嵌入至 (31-32a)

```lean
@PermR107Core.Shift.SymSquare.rows : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {A : ι × ι → ℝ}
  {x : ι → ℝ} {n d θ C : ℝ},
  PermR107Core.Shift.SymSquare ι A x n d θ C →
    ∀ (f : ι → ℝ), ∑ ij, A ij * (f ij.1 + f ij.2) = 2 * ∑ i, (∑ j, A (i, j)) * f i
```

<a id="t200"></a>
### [Shift.SymSquare.frobenius](PermR107Core/SpectralShiftAndCoupling.lean#L525)

§6 · 对称平方嵌入至 (31-32a)

```lean
@PermR107Core.Shift.SymSquare.frobenius : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {A : ι × ι → ℝ}
  {x : ι → ℝ} {n d θ C : ℝ}, PermR107Core.Shift.SymSquare ι A x n d θ C → ∑ ij, A ij ^ 2 ≤ 2 * d + 2 * n
```

<a id="t201"></a>
### [Shift.SymSquare.cubic](PermR107Core/SpectralShiftAndCoupling.lean#L539)

§6 · 对称平方嵌入至 (31-32a)

```lean
@PermR107Core.Shift.SymSquare.cubic : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {A : ι × ι → ℝ}
  {x : ι → ℝ} {n d θ C : ℝ},
  PermR107Core.Shift.SymSquare ι A x n d θ C → C ^ 2 / d ≤ ∑ i, x i ^ 3 + θ * C + PermR107Core.Shift.cross A x
```

<a id="t202"></a>
### [Shift.SymSquare.project](PermR107Core/SpectralShiftAndCoupling.lean#L562)

§6 · 对称平方嵌入至 (31-32a)

```lean
@PermR107Core.Shift.SymSquare.project : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {A : ι × ι → ℝ}
  {x : ι → ℝ} {n d θ C : ℝ},
  PermR107Core.Shift.SymSquare ι A x n d θ C →
    PermR107Core.Shift.cross A x ≤ C * √(2 * d + 2 * n - 4 * d ^ 2 / n ^ 2 - 2 * C / n)
```

<a id="t203"></a>
### [Shift.SymSquare.skewness](PermR107Core/SpectralShiftAndCoupling.lean#L611)

§6 · 对称平方嵌入至 (31-32a)

```lean
@PermR107Core.Shift.SymSquare.skewness : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {A : ι × ι → ℝ}
  {x : ι → ℝ} {n d θ C : ℝ},
  PermR107Core.Shift.SymSquare ι A x n d θ C →
    (-∑ i, x i ^ 3) / C ≤ min (θ - C / (n * θ)) (θ - C / d + √(2 * d + 2 * n - 4 * d ^ 2 / n ^ 2 - 2 * C / n))
```

<a id="t204"></a>
### [Shift.SymSquare.uniform_cross](PermR107Core/SpectralShiftAndCoupling.lean#L631)

附录 B · (G) 均匀边际

```lean
@PermR107Core.Shift.SymSquare.uniform_cross : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {A : ι × ι → ℝ} {x : ι → ℝ} {n d θ C : ℝ},
  PermR107Core.Shift.SymSquare ι A x n d θ C →
    (∀ (i : ι), ∑ j, A (i, j) = θ + x i) → PermR107Core.Shift.cross A x ≤ (1 - 2 * θ) * C + n * θ ^ 2 * (n + 1 - θ)
```

<a id="t205"></a>
### [Shift.SymSquare.uniform_skewness](PermR107Core/SpectralShiftAndCoupling.lean#L668)

附录 B · (G) 均匀边际

```lean
@PermR107Core.Shift.SymSquare.uniform_skewness : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {A : ι × ι → ℝ} {x : ι → ℝ} {n d θ C : ℝ},
  PermR107Core.Shift.SymSquare ι A x n d θ C →
    (∀ (i : ι), ∑ j, A (i, j) = θ + x i) →
      ∀ {Cl : ℝ}, 0 < Cl → Cl ≤ C → (-∑ i, x i ^ 3) / C ≤ θ - Cl / d + 1 - 2 * θ + n * θ ^ 2 * (n + 1 - θ) / Cl
```

<a id="t206"></a>
### [Shift.SymSquare.scaled_skewness](PermR107Core/SpectralShiftAndCoupling.lean#L693)

§6 · (31-32a) 网格尺度

```lean
@PermR107Core.Shift.SymSquare.scaled_skewness : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {A : ι × ι → ℝ} {x : ι → ℝ} {n d θ C : ℝ},
  PermR107Core.Shift.SymSquare ι A x n d θ C →
    ∀ {a₀ a₁ h₀ Θ u : ℝ},
      0 < θ →
        0 ≤ a₀ →
          a₀ ≤ d / n ^ 2 →
            d / n ^ 2 ≤ a₁ →
              0 ≤ h₀ →
                h₀ ≤ C / (d * n) →
                  0 ≤ 1 - 2 * a₀ - h₀ →
                    θ / n ≤ Θ →
                      1 / n ≤ u →
                        (-∑ i, x i ^ 3) / (n * C) ≤ min (Θ - a₀ * h₀ / Θ) (Θ - h₀ + √(2 * (a₁ * (1 - 2 * a₀ - h₀) + u)))
```

<a id="t207"></a>
### [Shift.τ_cfc](PermR107Core/SpectralShiftAndCoupling.lean#L744)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.τ_cfc : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) (f : ℝ → ℝ),
  PermR107Core.Shift.τ (cfc f B) = (∑ i, f (hB.eigenvalues i)) / ↑(Fintype.card ι)
```

<a id="t208"></a>
### [Shift.τ_sub_one_sq](PermR107Core/SpectralShiftAndCoupling.lean#L751)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.τ_sub_one_sq : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜} (hB : B.IsHermitian),
  PermR107Core.Shift.τ ((B - 1) ^ 2) = (∑ i, (hB.eigenvalues i - 1) ^ 2) / ↑(Fintype.card ι)
```

<a id="t209"></a>
### [Shift.norm_row](PermR107Core/SpectralShiftAndCoupling.lean#L766)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.norm_row : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : RCLike 𝕜] (M : Matrix ι ι 𝕜)
  (i : ι), RCLike.re ((M * star M) i i) = ∑ j, ‖M i j‖ ^ 2
```

<a id="t210"></a>
### [Shift.norm_col](PermR107Core/SpectralShiftAndCoupling.lean#L772)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.norm_col : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : RCLike 𝕜] (M : Matrix ι ι 𝕜)
  (j : ι), RCLike.re ((star M * M) j j) = ∑ i, ‖M i j‖ ^ 2
```

<a id="t211"></a>
### [Shift.overlap_left](PermR107Core/SpectralShiftAndCoupling.lean#L780)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.overlap_left : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] (D : ↥(Matrix.unitaryGroup ι 𝕜)) (f : ι → ℝ),
  ∑ ij, PermR107Core.Shift.overlap D ij * f ij.1 = (∑ i, f i) / ↑(Fintype.card ι)
```

<a id="t212"></a>
### [Shift.overlap_right](PermR107Core/SpectralShiftAndCoupling.lean#L789)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.overlap_right : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] (D : ↥(Matrix.unitaryGroup ι 𝕜)) (f : ι → ℝ),
  ∑ ij, PermR107Core.Shift.overlap D ij * f ij.2 = (∑ i, f i) / ↑(Fintype.card ι)
```

<a id="t213"></a>
### [Shift.unitary_hs](PermR107Core/SpectralShiftAndCoupling.lean#L798)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.unitary_hs : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜} (P Q : ↥(Matrix.unitaryGroup ι 𝕜)),
  B.IsHermitian → PermR107Core.Shift.τ (B ^ 2) = (∑ ij, ‖(star ↑P * B * ↑Q) ij.1 ij.2‖ ^ 2) / ↑(Fintype.card ι)
```

<a id="t214"></a>
### [Shift.to_diagonal_left](PermR107Core/SpectralShiftAndCoupling.lean#L811)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.to_diagonal_left : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜} (hB : B.IsHermitian),
  star ↑hB.eigenvectorUnitary * B = Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star ↑hB.eigenvectorUnitary
```

<a id="t215"></a>
### [Shift.to_diagonal_right](PermR107Core/SpectralShiftAndCoupling.lean#L818)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.to_diagonal_right : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {X : Matrix ι ι 𝕜} (hX : X.IsHermitian),
  X * ↑hX.eigenvectorUnitary = ↑hX.eigenvectorUnitary * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)
```

<a id="t216"></a>
### [Shift.overlap_hs](PermR107Core/SpectralShiftAndCoupling.lean#L826)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.overlap_hs : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B X : Matrix ι ι 𝕜} (hB : B.IsHermitian) (hX : X.IsHermitian),
  have D := star hB.eigenvectorUnitary * hX.eigenvectorUnitary;
  PermR107Core.Shift.τ ((B - 1 + X) ^ 2) =
    ∑ ij, PermR107Core.Shift.overlap D ij * (hB.eigenvalues ij.1 - 1 + hX.eigenvalues ij.2) ^ 2
```

<a id="t217"></a>
### [Shift.remainder_trace_matrix](PermR107Core/SpectralShiftAndCoupling.lean#L856)

引理 7 · 非交换谱基重叠及矩阵版 (I)

```lean
@PermR107Core.Shift.remainder_trace_matrix : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B X : Matrix ι ι 𝕜},
  B.IsHermitian →
    X.IsHermitian →
      ∀ {l g w v ν A₄ H₄ gq L : ℝ},
        1 < l →
          g < w →
            w < (1 + l) * g →
              0 ≤ ν →
                PermR107Core.Shift.τ ((B - 1) ^ 2) ≤ v + ν ^ 2 →
                  PermR107Core.Shift.τ ((B - 1 + X) ^ 2) ≤ ν ^ 2 →
                    PermR107Core.Shift.τ (X ^ 4) ≤ (A₄ + 1) * v ^ 2 + H₄ * (gq * L) ^ 2 * v →
                      have H := PermR107Core.Shift.cutoff l g w;
                      PermR107Core.Shift.τ (cfc (PermR107Core.Shift.rem l g w) B) ≤
                        (w - g) / (4 * H * (H - 1)) *
                          min (v + ν ^ 2) (2 * (ν + √((A₄ + 1) * v ^ 2 + H₄ * (gq * L) ^ 2 * v) / (2 * (H - 1))) ^ 2)
```

<a id="t218"></a>
### [Shift.qdiag_bounds](PermR107Core/SpectralShiftAndCoupling.lean#L887)

Segment 5 · 矩阵版 (K)

```lean
@PermR107Core.Shift.qdiag_bounds : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B P : Matrix ι ι 𝕜} (hB : B.IsHermitian),
  0 ≤ P → P ≤ 1 → ∀ (i : ι), PermR107Core.Shift.qdiag hB P i ∈ Set.Icc 0 1
```

<a id="t219"></a>
### [Shift.τ_test](PermR107Core/SpectralShiftAndCoupling.lean#L899)

Segment 5 · 矩阵版 (K)

```lean
@PermR107Core.Shift.τ_test : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) (P : Matrix ι ι 𝕜) (f : ℝ → ℝ),
  PermR107Core.Shift.τ (P * cfc f B) =
    ∑ i, 1 / ↑(Fintype.card ι) * PermR107Core.Shift.qdiag hB P i * f (hB.eigenvalues i)
```

<a id="t220"></a>
### [Shift.cfc_product](PermR107Core/SpectralShiftAndCoupling.lean#L908)

Segment 5 · 矩阵版 (K)

```lean
@PermR107Core.Shift.cfc_product : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜},
  B.IsHermitian → ∀ (f g : ℝ → ℝ), cfc f B * cfc g B = cfc (fun x => f x * g x) B
```

<a id="t221"></a>
### [Shift.cfc_compl](PermR107Core/SpectralShiftAndCoupling.lean#L914)

Segment 5 · 矩阵版 (K)

```lean
@PermR107Core.Shift.cfc_compl : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜}, B.IsHermitian → ∀ (f : ℝ → ℝ), 1 - cfc f B = cfc (fun x => 1 - f x) B
```

<a id="t222"></a>
### [Shift.τ_paired](PermR107Core/SpectralShiftAndCoupling.lean#L922)

Segment 5 · 矩阵版 (K)

```lean
@PermR107Core.Shift.τ_paired : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) (P : Matrix ι ι 𝕜) (f g : ℝ → ℝ),
  PermR107Core.Shift.τ (cfc f B * P * cfc g B) =
    ∑ i, 1 / ↑(Fintype.card ι) * PermR107Core.Shift.qdiag hB P i * f (hB.eigenvalues i) * g (hB.eigenvalues i)
```

<a id="t223"></a>
### [Shift.two_mean_centering_matrix](PermR107Core/SpectralShiftAndCoupling.lean#L932)

Segment 5 · 矩阵版 (K)

```lean
@PermR107Core.Shift.two_mean_centering_matrix : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] [inst_2 : RCLike 𝕜] {B P : Matrix ι ι 𝕜},
  B.PosSemidef →
    0 ≤ P →
      P ≤ 1 →
        ∀ {l η : ℝ},
          1 < l →
            PermR107Core.Shift.τ ((1 - cfc (PermR107Core.Shift.G l) B) ^ 2) ≤ η →
              have y := PermR107Core.Shift.τ (cfc (PermR107Core.Shift.U l) B * P * cfc (PermR107Core.Shift.U l) B);
              have y₁ := PermR107Core.Shift.τ (cfc (PermR107Core.Shift.G l) B * P * cfc (PermR107Core.Shift.U l) B);
              have z := PermR107Core.Shift.τ (P * (1 - cfc (PermR107Core.Shift.G l) B));
              y - z ≤ y₁ ∧ y - √(y * η) ≤ y - z
```

<a id="t224"></a>
### [Shift.τ_power](PermR107Core/SpectralShiftAndCoupling.lean#L965)

附录 B · 矩阵版 (107-9)

```lean
@PermR107Core.Shift.τ_power : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : RCLike 𝕜] {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) (m : ℕ),
  PermR107Core.Shift.τ (X ^ m) = ∑ i, 1 / ↑(Fintype.card ι) * hX.eigenvalues i ^ m
```

<a id="t225"></a>
### [Shift.coupled_truncation_matrix](PermR107Core/SpectralShiftAndCoupling.lean#L970)

附录 B · 矩阵版 (107-9)

```lean
@PermR107Core.Shift.coupled_truncation_matrix : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] [inst_2 : RCLike 𝕜] {X : Matrix ι ι 𝕜} [Nonempty ι],
  X.IsHermitian →
    ∀ {v A γ β K b c : ℝ},
      PermR107Core.Shift.τ X = 0 →
        PermR107Core.Shift.τ (X ^ 2) = v →
          PermR107Core.Shift.τ (X ^ 3) ≤ K * v →
            PermR107Core.Shift.τ (X ^ 4) - v ^ 2 ≤ A * v ^ 2 + γ * v - β * PermR107Core.Shift.τ (X ^ 3) →
              β ≤ 4 * b →
                PermR107Core.Shift.τ (cfc (fun x => x ^ 2 + 2 * b * x - c) X ^ 2) ≤
                  A * v ^ 2 + (v - c) ^ 2 + (γ + 4 * b ^ 2 + (4 * b - β) * K) * v
```

<a id="t226"></a>
### [Shift.coupled_walk_truncation](PermR107Core/SpectralShiftAndCoupling.lean#L992)

附录 B · 矩阵版 (107-9)

```lean
@PermR107Core.Shift.coupled_walk_truncation : ∀ {ι : Type u_1} {κ : Type u_2} {𝕜 : Type u_3} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] [inst_2 : RCLike 𝕜] {X : Matrix ι ι 𝕜} [Nonempty ι] [inst_4 : Fintype κ]
  [inst_5 : DecidableEq κ] {H : Matrix κ κ 𝕜},
  H.IsHermitian →
    X.IsHermitian →
      ∀ {θ L C p q g v K b c Dₕ Uₕ : ℝ},
        (algebraMap ℝ (Matrix κ κ 𝕜)) (-θ) ≤ H →
          H ≤ (algebraMap ℝ (Matrix κ κ 𝕜)) L →
            0 < p →
              0 ≤ q →
                RCLike.re (H ^ 2).trace = C →
                  PermR107Core.Shift.τ X = 0 →
                    PermR107Core.Shift.τ (X ^ 2) = v →
                      v = p * g ^ 2 * C →
                        PermR107Core.Shift.τ (X ^ 3) = -p * g ^ 3 * RCLike.re (H ^ 3).trace →
                          PermR107Core.Shift.τ (X ^ 4) =
                              g ^ 4 * (3 * q * C ^ 2 + (p + 2 * q) * RCLike.re (H ^ 4).trace + 8 * q * (Uₕ - 2 * Dₕ)) →
                            Uₕ ≤ Dₕ →
                              0 ≤ Dₕ →
                                PermR107Core.Shift.τ (X ^ 3) ≤ K * v →
                                  (1 + 2 * q / p) * g * (L - θ) ≤ 4 * b →
                                    PermR107Core.Shift.τ (cfc (fun x => x ^ 2 + 2 * b * x - c) X ^ 2) ≤
                                      (3 * q / p ^ 2 - 1) * v ^ 2 + (v - c) ^ 2 +
                                        ((1 + 2 * q / p) * g ^ 2 * L * θ + 4 * b ^ 2 +
                                            (4 * b - (1 + 2 * q / p) * g * (L - θ)) * K) *
                                          v
```

<a id="t227"></a>
### [Shift.uniform_skewness_matrix](PermR107Core/SpectralShiftAndCoupling.lean#L1022)

附录 B · 矩阵版 (G)

```lean
@PermR107Core.Shift.uniform_skewness_matrix : ∀ {ι : Type u_1} {𝕜 : Type u_2} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] [inst_2 : RCLike 𝕜] [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian),
  H.trace = 0 →
    ∀ {θ d Cl : ℝ},
      0 < d →
        ↑(Fintype.card ι) * θ = 2 * d →
          0 < Cl →
            Cl ≤ RCLike.re (H ^ 2).trace →
              ∀ (a : ι → ι → ℝ),
                (∀ (i j : ι), a i j = a j i) →
                  (∀ (i j : ι), a i j ∈ Set.Icc 0 1) →
                    (∀ (i : ι), ∑ j, PermR107Core.Shift.symEntries a (i, j) = θ + hH.eigenvalues i) →
                      -RCLike.re (H ^ 3).trace / RCLike.re (H ^ 2).trace ≤
                        θ - Cl / d + 1 - 2 * θ + ↑(Fintype.card ι) * θ ^ 2 * (↑(Fintype.card ι) + 1 - θ) / Cl
```

<a id="t228"></a>
### [Shift.shifted_threshold_global](PermR107Core/SpectralShiftAndCoupling.lean#L1056)

Segment 5 · 联合 (H) 和移位阈值

```lean
@PermR107Core.Shift.shifted_threshold_global : ∀ {l w s b : ℝ},
  1 < l →
    l ≤ 2 →
      0 < s →
        0 ≤ w →
          (s < w → w < (1 + l) * s) →
            0 ≤ b →
              (1 - PermR107Core.Shift.G l b) ^ 2 + PermR107Core.Shift.shiftLeft l s w b ≤
                -PermR107Core.Shift.penalty l s w * PermR107Core.Shift.U l b ^ 2 +
                    (1 + w) * l ^ 2 * max (1 - b - (1 - 1 / l + PermR107Core.Shift.shiftHeight l w / l)) 0 ^ 2 +
                  PermR107Core.Shift.rem l s w b
```

## DirectedRoots

<a id="t229"></a>
### [scale_pos](PermR107Core/DirectedRoots.lean#L16)

附录 C · root 有向整数平方根及网格见证

```lean
PermR107Core.scale_pos : 0 < PermR107Core.rootScale
```

<a id="t230"></a>
### [root_lo_nonneg](PermR107Core/DirectedRoots.lean#L18)

附录 C · root 有向整数平方根及网格见证

```lean
PermR107Core.root_lo_nonneg : ∀ (q : ℚ), 0 ≤ PermR107Core.root_lo q
```

<a id="t231"></a>
### [root_le_up](PermR107Core/DirectedRoots.lean#L21)

附录 C · root 有向整数平方根及网格见证

```lean
PermR107Core.root_le_up : ∀ (q : ℚ), PermR107Core.root_lo q ≤ PermR107Core.root_up q
```

<a id="t232"></a>
### [root_lo_sound](PermR107Core/DirectedRoots.lean#L27)

附录 C · root 有向整数平方根及网格见证

```lean
@PermR107Core.root_lo_sound : ∀ {q : ℚ}, 0 ≤ q → PermR107Core.root_lo q ^ 2 ≤ q
```

<a id="t233"></a>
### [root_up_sound](PermR107Core/DirectedRoots.lean#L33)

附录 C · root 有向整数平方根及网格见证

```lean
@PermR107Core.root_up_sound : ∀ {q : ℚ}, 0 ≤ q → q ≤ PermR107Core.root_up q ^ 2
```

<a id="t234"></a>
### [root_enclosure](PermR107Core/DirectedRoots.lean#L42)

附录 C · root 有向整数平方根及网格见证

```lean
@PermR107Core.root_enclosure : ∀ {q : ℚ},
  0 ≤ q → 0 ≤ ↑(PermR107Core.root_lo q) ∧ ↑(PermR107Core.root_lo q) ≤ √↑q ∧ √↑q ≤ ↑(PermR107Core.root_up q)
```

<a id="t235"></a>
### [root_grid](PermR107Core/DirectedRoots.lean#L50)

附录 C · root 有向整数平方根及网格见证

```lean
@PermR107Core.root_grid : ∀ {q : ℚ} {m : ℕ},
  0 ≤ q →
    ↑m ^ 2 < q * PermR107Core.rootScale ^ 2 →
      q * PermR107Core.rootScale ^ 2 < (↑m + 1) ^ 2 →
        PermR107Core.root_lo q = ↑m / PermR107Core.rootScale ∧
          PermR107Core.root_up q = (↑m + 1) / PermR107Core.rootScale
```

## RationalChecks

<a id="t236"></a>
### [tangent_cert_sound](PermR107Core/RationalChecks.lean#L15)

附录 C · tangent 与 (107-1) 降分母的可靠性

```lean
@PermR107Core.tangent_cert_sound : ∀ {a b c rad lo hi : ℚ},
  PermR107Core.tangent_cert a b c rad = some (lo, hi) →
    0 ≤ ↑b ∧ ∃ u, ↑a < u ∧ 0 < ↑lo ∧ ↑lo ≤ 2 * (u + ↑b) ∧ 2 * (u + ↑b) ≤ ↑hi ∧ ↑c = ↑a * (2 * (u + ↑b)) - u ^ 2
```

<a id="t237"></a>
### [tangent_cert_bound](PermR107Core/RationalChecks.lean#L40)

附录 C · tangent 与 (107-1) 降分母的可靠性

```lean
@PermR107Core.tangent_cert_bound : ∀ {ι : Type u_1} [inst : Fintype ι] (p x : ι → ℝ) {a b c rad lo hi : ℚ} {κ v R : ℝ},
  PermR107Core.tangent_cert a b c rad = some (lo, hi) →
    (∀ (i : ι), 0 ≤ p i) →
      ∑ i, p i = 1 →
        ∑ i, p i * x i = 0 →
          ∑ i, p i * x i ^ 2 = v →
            ∑ i, p i * x i ^ 3 ≤ κ * v →
              ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R →
                ∑ i, p i * max (x i - ↑a) 0 ^ 2 ≤ (R + (v - ↑c) ^ 2 + 4 * ↑b ^ 2 * v + 4 * ↑b * κ * v) / ↑lo ^ 2
```

<a id="t238"></a>
### [roundedCharge_sound](PermR107Core/RationalChecks.lean#L73)

附录 C · joint_cost 与 (32c) 舍入可靠性

```lean
@PermR107Core.roundedCharge_sound : ∀ {gap r A E : ℚ},
  0 < gap →
    0 < r →
      0 ≤ A →
        0 ≤ E →
          PermR107Core.charge (↑A + ↑E) (↑gap) (↑A / (↑A + ↑E) / PermR107Core.L22 ↑r) ≤
            ↑(PermR107Core.roundedCharge gap r A E)
```

<a id="t239"></a>
### [joint_cost_cert_sound](PermR107Core/RationalChecks.lean#L99)

附录 C · joint_cost 与 (32c) 舍入可靠性

```lean
@PermR107Core.joint_cost_cert_sound : ∀ {gap lim delta ell eps cross out : ℚ},
  PermR107Core.joint_cost_cert gap lim delta ell eps cross = some out →
    ∀ {y : ℝ},
      0 ≤ y →
        0 ≤ y - y ^ 2 / PermR107Core.L22 ↑(PermR107Core.jointRatio lim delta ell) →
          have r := PermR107Core.jointRatio lim delta ell;
          have rad := PermR107Core.jointRad r lim delta ell cross;
          ↑lim * √↑rad * √(y - y ^ 2 / PermR107Core.L22 ↑r) + √(↑lim ^ 3) * ↑eps * √y - ↑gap * y ≤ ↑out
```

## Regression

<a id="t240"></a>
### [anti_bug_001](PermR107Core/Regression.lean#L27)

附录 C · anti_bug 三个 C-01 反例的有理夹逼

```lean
PermR107Core.anti_bug_001 : PermR107Core.C01 (1 / 1000)
```

<a id="t241"></a>
### [anti_bug_01](PermR107Core/Regression.lean#L38)

附录 C · anti_bug 三个 C-01 反例的有理夹逼

```lean
PermR107Core.anti_bug_01 : PermR107Core.C01 (1 / 100)
```

<a id="t242"></a>
### [anti_bug_05](PermR107Core/Regression.lean#L49)

附录 C · anti_bug 三个 C-01 反例的有理夹逼

```lean
PermR107Core.anti_bug_05 : PermR107Core.C01 (1 / 20)
```

<a id="t243"></a>
### [jacobi_6_625](PermR107Core/Regression.lean#L96)

附录 C · anti_bug 的 Jacobi 矩、特征向量、权重和四次式

```lean
PermR107Core.jacobi_6_625 : PermR107Core.jacobi_test (4 / 25) (1 / 25) (1 / 5) (2 / 625) (-1 / 5) 0 (2 / 5) (1 / 3)
    (1 / 2) (1 / 6) (6 / 625) ∧
  6 / 625 = 96e-4
```

<a id="t244"></a>
### [jacobi_73_64](PermR107Core/Regression.lean#L102)

附录 C · anti_bug 的 Jacobi 矩、特征向量、权重和四次式

```lean
PermR107Core.jacobi_73_64 : PermR107Core.jacobi_test (73 / 64) 1 (7 / 8) (21 / 16) (-3 / 4) (3 / 4) 2 (20 / 33) (4 / 15)
    (7 / 55) (385 / 4096) ∧
  have B := fun x => x ^ 2 - 2 * (73 / 64) * x + 1;
  have eqn := fun x => (x ^ 2 - x - 1) * (B x + 73 / 64) - (21 / 16 - 1) * (1 + 73 / 64 * x);
  2 * B 2 = 7 / 8 ∧
    7 / 8 < 1 ∧
      (2 ^ 2 - 1) * B 2 = 21 / 16 ∧
        1 < 21 / 16 ∧ eqn (9 / 5) < 0 ∧ 0 < eqn 2 ∧ 2 * B 2 < 1 ∧ (2 * B 2 - 7 / 8) / (2 * (1 + 73 / 64 * 2)) = 0
```

<a id="t245"></a>
### [jacobi_wrong_price](PermR107Core/Regression.lean#L111)

附录 C · anti_bug 的 Jacobi 矩、特征向量、权重和四次式

```lean
PermR107Core.jacobi_wrong_price : have a := 4 / 25;
have v := 1 / 25;
have D := 2 * (a + PermR107Core.root_lo (a ^ 2 + (4 * a + 1) * v) + 2 * v);
(2 / 625 + 16 * v ^ 3 + 8 * v ^ 2 * (1 / 5)) / D ^ 2 < 5774e-6 ∧ 5774e-6 < 6 / 625
```

## RationalKernel

<a id="t246"></a>
### [jointRad_eq](PermR107Core/RationalKernel.lean#L11)

附录 C · joint_cost 根式与 (32c) 的二次型

```lean
@PermR107Core.jointRad_eq : ∀ {r : ℚ},
  0 < r →
    ∀ (l d e c : ℚ),
      ↑(PermR107Core.jointRad r l d e c) =
        PermR107Core.L11 ↑r * ↑d ^ 2 + 2 * PermR107Core.L12 ↑r * ↑l * ↑c + PermR107Core.L22 ↑r * ↑l ^ 2 * ↑e ^ 2
```

<a id="t247"></a>
### [mismatch_rejected](PermR107Core/RationalKernel.lean#L21)

附录 C · 受污染根式的拒绝与精确两原子反例

```lean
PermR107Core.mismatch_rejected : ∀ (a v : ℚ),
  0 < v → PermR107Core.tangent_cert a (2 * v) v (a ^ 2 + (4 * a + 1) * v) = none
```

<a id="t248"></a>
### [wrong_two_point](PermR107Core/RationalKernel.lean#L44)

附录 C · 受污染根式的拒绝与精确两原子反例

```lean
@PermR107Core.wrong_two_point : ∀ {a v lo hi u : ℝ},
  1 / 16 ≤ a →
    0 < v →
      a < lo →
        lo ≤ u →
          u ≤ hi →
            0 < lo - v / lo →
              v * (hi - v / hi + 4 * v) ^ 2 / (4 * (lo + 2 * v) ^ 2) < v * (lo - a) ^ 2 / (hi ^ 2 + v) →
                have k := u - v / u;
                have p := PermR107Core.Jacobi.twoP u (-(v / u));
                have x := PermR107Core.Jacobi.twoX u (-(v / u));
                PermR107Core.Jacobi.ExactLaw v k (k ^ 2 * v) p x ∧
                  v * (k + 4 * v) ^ 2 / (4 * (u + 2 * v) ^ 2) < PermR107Core.Jacobi.value a p x ∧
                    PermR107Core.Jacobi.value a p x ≤
                      (k ^ 2 * v + v ^ 2 / 4 + 64 * v ^ 3 + 16 * k * v ^ 2) / (4 * PermR107Core.D4 a v ^ 2)
```

<a id="t249"></a>
### [C01.sign_failure](PermR107Core/RationalKernel.lean#L85)

附录 C · 受污染根式的拒绝与精确两原子反例

```lean
@PermR107Core.C01.sign_failure : ∀ {v : ℚ}, PermR107Core.C01 v → 0 < v → PermR107Core.SignFailure ↑v
```

<a id="t250"></a>
### [anti_bug](PermR107Core/RationalKernel.lean#L104)

附录 C · 受污染根式的拒绝与精确两原子反例

```lean
PermR107Core.anti_bug : PermR107Core.SignFailure (1 / 1000) ∧
  PermR107Core.SignFailure (1 / 100) ∧ PermR107Core.SignFailure (1 / 20)
```

## Rademacher

<a id="t251"></a>
### [Rademacher.avg_zero](PermR107Core/Rademacher.lean#L11)

§7.2 · 公平符号的条件平均与零点质量

```lean
PermR107Core.Rademacher.avg_zero : ∀ (f : ℤ → ℚ), PermR107Core.Rademacher.avg 0 f = f 0
```

<a id="t252"></a>
### [Rademacher.avg_succ](PermR107Core/Rademacher.lean#L13)

§7.2 · 公平符号的条件平均与零点质量

```lean
PermR107Core.Rademacher.avg_succ : ∀ (n : ℕ) (f : ℤ → ℚ),
  PermR107Core.Rademacher.avg (n + 1) f = PermR107Core.Rademacher.avg n fun z => (f (z + 1) + f (z - 1)) / 2
```

<a id="t253"></a>
### [Rademacher.avg_add](PermR107Core/Rademacher.lean#L16)

§7.2 · 公平符号的条件平均与零点质量

```lean
PermR107Core.Rademacher.avg_add : ∀ (n : ℕ) (f g : ℤ → ℚ),
  (PermR107Core.Rademacher.avg n fun z => f z + g z) = PermR107Core.Rademacher.avg n f + PermR107Core.Rademacher.avg n g
```

<a id="t254"></a>
### [Rademacher.avg_scale](PermR107Core/Rademacher.lean#L26)

§7.2 · 公平符号的条件平均与零点质量

```lean
PermR107Core.Rademacher.avg_scale : ∀ (n : ℕ) (r : ℚ) (f : ℤ → ℚ),
  (PermR107Core.Rademacher.avg n fun z => r * f z) = r * PermR107Core.Rademacher.avg n f
```

<a id="t255"></a>
### [Rademacher.avg_nonneg](PermR107Core/Rademacher.lean#L36)

§7.2 · 公平符号的条件平均与零点质量

```lean
PermR107Core.Rademacher.avg_nonneg : ∀ (n : ℕ) (f : ℤ → ℚ), (∀ (z : ℤ), 0 ≤ f z) → 0 ≤ PermR107Core.Rademacher.avg n f
```

<a id="t256"></a>
### [Rademacher.avg_parity](PermR107Core/Rademacher.lean#L43)

§7.2 · 公平符号的条件平均与零点质量

```lean
PermR107Core.Rademacher.avg_parity : ∀ (n : ℕ) (f : ℤ → ℚ),
  (∀ (z : ℤ), z % 2 = ↑n % 2 → f z = 0) → PermR107Core.Rademacher.avg n f = 0
```

<a id="t257"></a>
### [Rademacher.discrete_parts](PermR107Core/Rademacher.lean#L54)

§7.2 · 公平符号的条件平均与零点质量

```lean
PermR107Core.Rademacher.discrete_parts : ∀ (n : ℕ) (f : ℤ → ℚ),
  (PermR107Core.Rademacher.avg (n + 1) fun z => ↑z * f z) =
    (↑n + 1) * PermR107Core.Rademacher.avg n fun z => (f (z + 1) - f (z - 1)) / 2
```

<a id="t258"></a>
### [Rademacher.abs_parts](PermR107Core/Rademacher.lean#L87)

§7.2 · 一至七阶奇绝对矩更新

```lean
PermR107Core.Rademacher.abs_parts : ∀ (n : ℕ),
  PermR107Core.Rademacher.moment 1 (n + 1) =
    (↑n + 1) *
      (PermR107Core.Rademacher.avg n PermR107Core.Rademacher.δ +
        PermR107Core.Rademacher.avg (n + 1) PermR107Core.Rademacher.δ)
```

<a id="t259"></a>
### [Rademacher.zero_mass](PermR107Core/Rademacher.lean#L101)

§7.2 · 一至七阶奇绝对矩更新

```lean
PermR107Core.Rademacher.zero_mass : ∀ (n : ℕ),
  ↑n * PermR107Core.Rademacher.avg n PermR107Core.Rademacher.δ =
    PermR107Core.Rademacher.parity n * PermR107Core.Rademacher.moment 1 n
```

<a id="t260"></a>
### [Rademacher.step1](PermR107Core/Rademacher.lean#L116)

§7.2 · 一至七阶奇绝对矩更新

```lean
PermR107Core.Rademacher.step1 : ∀ (n : ℕ),
  PermR107Core.Rademacher.moment 1 (n + 1) =
    PermR107Core.Rademacher.moment 1 n + PermR107Core.Rademacher.avg n PermR107Core.Rademacher.δ
```

<a id="t261"></a>
### [Rademacher.step3](PermR107Core/Rademacher.lean#L136)

§7.2 · 一至七阶奇绝对矩更新

```lean
PermR107Core.Rademacher.step3 : ∀ (n : ℕ),
  PermR107Core.Rademacher.moment 3 (n + 1) =
    PermR107Core.Rademacher.moment 3 n + 3 * PermR107Core.Rademacher.moment 1 n +
      PermR107Core.Rademacher.avg n PermR107Core.Rademacher.δ
```

<a id="t262"></a>
### [Rademacher.step5](PermR107Core/Rademacher.lean#L156)

§7.2 · 一至七阶奇绝对矩更新

```lean
PermR107Core.Rademacher.step5 : ∀ (n : ℕ),
  PermR107Core.Rademacher.moment 5 (n + 1) =
    PermR107Core.Rademacher.moment 5 n + 5 * PermR107Core.Rademacher.moment 1 n +
        10 * PermR107Core.Rademacher.moment 3 n +
      PermR107Core.Rademacher.avg n PermR107Core.Rademacher.δ
```

<a id="t263"></a>
### [Rademacher.step7](PermR107Core/Rademacher.lean#L176)

§7.2 · 归一化奇矩递推、奇偶闭式与全阶上界

```lean
PermR107Core.Rademacher.step7 : ∀ (n : ℕ),
  PermR107Core.Rademacher.moment 7 (n + 1) =
    PermR107Core.Rademacher.moment 7 n + 7 * PermR107Core.Rademacher.moment 1 n +
          35 * PermR107Core.Rademacher.moment 3 n +
        21 * PermR107Core.Rademacher.moment 5 n +
      PermR107Core.Rademacher.avg n PermR107Core.Rademacher.δ
```

<a id="t264"></a>
### [Rademacher.abs_pos](PermR107Core/Rademacher.lean#L197)

§7.2 · 归一化奇矩递推、奇偶闭式与全阶上界

```lean
@PermR107Core.Rademacher.abs_pos : ∀ {n : ℕ}, 0 < n → 0 < PermR107Core.Rademacher.moment 1 n
```

<a id="t265"></a>
### [Rademacher.normalized_step](PermR107Core/Rademacher.lean#L209)

§7.2 · 归一化奇矩递推、奇偶闭式与全阶上界

```lean
@PermR107Core.Rademacher.normalized_step : ∀ {n k : ℕ} {x : ℚ},
  0 < n →
    PermR107Core.Rademacher.moment k (n + 1) =
        x * PermR107Core.Rademacher.moment 1 n + PermR107Core.Rademacher.avg n PermR107Core.Rademacher.δ →
      (↑n + PermR107Core.Rademacher.parity n) * PermR107Core.Rademacher.ratio k (n + 1) =
        ↑n * x + PermR107Core.Rademacher.parity n
```

<a id="t266"></a>
### [Rademacher.odd_moment_recurrence](PermR107Core/Rademacher.lean#L221)

§7.2 · 归一化奇矩递推、奇偶闭式与全阶上界

```lean
@PermR107Core.Rademacher.odd_moment_recurrence : ∀ {n : ℕ},
  0 < n →
    (↑n + PermR107Core.Rademacher.parity n) * PermR107Core.Rademacher.ratio 3 (n + 1) =
        ↑n * (PermR107Core.Rademacher.ratio 3 n + 3) + PermR107Core.Rademacher.parity n ∧
      (↑n + PermR107Core.Rademacher.parity n) * PermR107Core.Rademacher.ratio 5 (n + 1) =
          ↑n * (PermR107Core.Rademacher.ratio 5 n + 10 * PermR107Core.Rademacher.ratio 3 n + 5) +
            PermR107Core.Rademacher.parity n ∧
        (↑n + PermR107Core.Rademacher.parity n) * PermR107Core.Rademacher.ratio 7 (n + 1) =
          ↑n *
              (PermR107Core.Rademacher.ratio 7 n + 21 * PermR107Core.Rademacher.ratio 5 n +
                  35 * PermR107Core.Rademacher.ratio 3 n +
                7) +
            PermR107Core.Rademacher.parity n
```

<a id="t267"></a>
### [Rademacher.odd_moment_formula](PermR107Core/Rademacher.lean#L244)

§7.2 · 归一化奇矩递推、奇偶闭式与全阶上界

```lean
@PermR107Core.Rademacher.odd_moment_formula : ∀ {n : ℕ},
  0 < n →
    PermR107Core.Rademacher.ratio 3 n = PermR107Core.Rademacher.bFormula n ∧
      PermR107Core.Rademacher.ratio 5 n = PermR107Core.Rademacher.cFormula n ∧
        PermR107Core.Rademacher.ratio 7 n = PermR107Core.Rademacher.dFormula n
```

<a id="t268"></a>
### [Rademacher.odd_moment_bounds](PermR107Core/Rademacher.lean#L266)

§7.2 · 归一化奇矩递推、奇偶闭式与全阶上界

```lean
@PermR107Core.Rademacher.odd_moment_bounds : ∀ {n : ℕ},
  0 < n →
    PermR107Core.Rademacher.ratio 3 n ≤ 2 * ↑n ∧
      PermR107Core.Rademacher.ratio 5 n ≤ 8 * ↑n ^ 2 ∧ PermR107Core.Rademacher.ratio 7 n ≤ 48 * ↑n ^ 3
```
