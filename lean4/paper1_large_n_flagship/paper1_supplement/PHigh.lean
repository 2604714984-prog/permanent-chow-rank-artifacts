import PermExit1.MergeHigh
import PermExit1P3C.RunAndGrowth
import PermExit1.F3Mark

/-! Scalar version of the ordered projection. The projection and
rank-nullity proof is adapted from RunAndGrowth.highProjectionT, with
the scalar degrees free and the recovery taken from the actual identity.
It requires neither a cover run nor a chosen grid lift. -/
noncomputable section
namespace PermExit1P3C.Scalar
open Module
set_option maxHeartbeats 9000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1800
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
  {L : ι → Parent K n} {w : ι → K} {n2 : 2 ≤ n} {p ℓ : ℕ}

def actions (L : ι → Parent K n) (n2 : 2 ≤ n) (hp : p + 2 = ℓ) (he : 1 ≤ ℓ ∧ ℓ < n) :
    ActPack K n ι L n2 (ordinary K n ι L n2) p ℓ hp he := by
  refine
    { μ1_p := mulOpTransport (show 1 + p = p + 1 by omega)
      μ1_p1 := mulOpTransport (show 1 + (p + 1) = ℓ by omega)
      μ2 := (mulOpTransport (show 2 + p = ℓ by omega)).comp (J_phys K n (by omega)).subtype
      compat_p := fun f x => ⟨fun _ => rfl, rfl⟩
      compat_p1 := fun f x => ⟨fun _ => rfl, rfl⟩
      compat_2 := fun Q x => ⟨fun _ => rfl, rfl⟩
      comm := fun f g x => by
        let x' : Op K n p := x
        apply Op.ext; apply Subtype.ext
        change (mulOpTransport (show 1 + (p + 1) = ℓ by omega) f
            (mulOpTransport (show 1 + p = p + 1 by omega) g x')).val.1 =
          (mulOpTransport (show 1 + (p + 1) = ℓ by omega) g
            (mulOpTransport (show 1 + p = p + 1 by omega) f x')).val.1
        rw [mulOpTransport_val, mulOpTransport_val, mulOpTransport_val, mulOpTransport_val]
        exact mul_left_comm f.val.1 g.val.1 x'.val.1
      deg2_eq := fun Q f g hQ x => by
        let x' : Op K n p := x
        apply Op.ext; apply Subtype.ext
        change (mulOpTransport (show 2 + p = ℓ by omega) Q.1 x').val.1 =
          (mulOpTransport (show 1 + (p + 1) = ℓ by omega) f
            (mulOpTransport (show 1 + p = p + 1 by omega) g x')).val.1
        rw [mulOpTransport_val, mulOpTransport_val, mulOpTransport_val]
        have hQv : Q.1.val.1 = f.val.1 * g.val.1 := by
          have := congrArg (fun a : Op K n 2 => a.val.1) hQ
          rw [opTransport_val, mulOp_val] at this
          exact this
        rw [hQv, mul_assoc]
      deg2_lin := fun Q c hQ x => by
        let x' : Op K n p := x
        apply Op.ext; apply Subtype.ext
        change (mulOpTransport (show 2 + p = ℓ by omega) Q.1 x').val.1 =
          (∑ gc : Cell n × Cell n, c gc •
            mulOpTransport (show 1 + (p + 1) = ℓ by omega) (opX K n gc.1)
              (mulOpTransport (show 1 + p = p + 1 by omega) (opX K n gc.2) x')).val.1
        rw [mulOpTransport_val, Op.val_finset_sum, Submodule.coe_sum]
        have hQv : Q.1.val.1 = ∑ gc : Cell n × Cell n,
            c gc • ((opX K n gc.1).val.1 * (opX K n gc.2).val.1) := by
          have := congrArg (fun a : Op K n 2 => a.val.1) hQ
          rw [Op.val_finset_sum, Submodule.coe_sum] at this
          rw [this]
          refine Finset.sum_congr rfl (fun gc _ => ?_)
          change c gc • (opTransport (show 1 + 1 = 2 by omega) (mulOp K n 1 1 (opX K n gc.1) (opX K n gc.2))).val.1 = _
          rw [opTransport_val, mulOp_val]
        rw [hQv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun gc _ => ?_)
        change c gc • ((opX K n gc.1).val.1 * (opX K n gc.2).val.1) * x'.val.1 =
          c gc • (mulOpTransport _ (opX K n gc.1) (mulOpTransport _ (opX K n gc.2) x')).val.1
        rw [mulOpTransport_val, mulOpTransport_val, smul_mul_assoc, mul_assoc] }

theorem recover (ht : PermExit1.TrueTable w L) (n2 : 2 ≤ n) (j : ℕ) (hj : j ≤ n) :
    ∃ R : TupleSpace K n ι (n - j) →ₗ[K] Hom K n (n - j),
      ∀ x, R (fullTupleMap (ordinary K n ι L n2) j hj x) =
        targetMap (ordinary K n ι L n2) j hj x := by
  let R : TupleSpace K n ι (n - j) →ₗ[K] Hom K n (n - j) :=
    ∑ i, w i • LinearMap.proj i
  refine ⟨R,?_⟩
  intro x
  simp only [R,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  change ∑ i, w i • diff K n j n hj x (term K n (L i)) =
    diff K n j n hj x (target K n)
  rw [Perm86.Merge.target_eq,← show PermExit1.eval w L = PermExit1.target K n from ht]
  simp only [Perm86.Merge.term_eq,PermExit1.eval,map_sum,map_smul]

variable [DecidableEq ι]

theorem projection (ht : PermExit1.TrueTable w L)
    (slot : SlotHooks K n ι L n2) (hp : p + 2 = ℓ) (he : 1 ≤ ℓ ∧ ℓ < n)
    (ord : IndexOrder ι)
    (split : ActualPartition K n ι L n2 (ordinary K n ι L n2) ord p (by omega))
    (ordered : ∀ i ∈ split.high, ∀ j ∈ split.low, ord.enum.symm i < ord.enum.symm j) :
    let a := ordinary K n ι L n2
    let θ := ∑ i ∈ split.H, min (vInc a (ord.beforeEl i) i p (by omega))
      (Cbin n p - vInc a (ord.beforeEl i) i p (by omega))
    let q := kRank a Finset.univ ℓ (by omega) - kRank a (split.D1 ∪ split.H) ℓ (by omega)
    ∃ B : HighData K n ι L n2 slot p ℓ hp he a, B.order = ord ∧
      B.split.D1 = split.D1 ∧ B.split.H = split.H ∧ B.split.high = split.high ∧
      B.split.low = split.low ∧
      (∑ i ∈ split.high, vInc a (ord.beforeEl i) i p (by omega)) =
        Module.finrank K (LinearMap.range (highEval slot a B.split.D1 B.split.high p (by omega))) ∧
      Module.finrank K (LinearMap.ker B.π) ≤ θ ∧
      Module.finrank K (highErr slot a B.split.D1 B.split.high p ℓ hp he B.π) ≤
        Jstar K n n2 * θ + (∑ i ∈ split.low, bInc a (ord.beforeEl i) i ℓ (by omega)) + q := by
  intro a θ q
  have hp_le : p ≤ n := by omega
  have hℓ_le : ℓ ≤ n := by omega
  have subhi : split.high ⊆ split.H := split.split_union ▸ Finset.subset_union_left
  have sublo : split.low ⊆ split.H := split.split_union ▸ Finset.subset_union_right
  -- Construct `π` and `Hlift` via complementary projection and right inverse
  let ν := highNu slot split.high p
  let E := highEval slot a split.D1 split.high p hp_le
  let W : Submodule K (highSlotSpace slot split.high p) := Submodule.comap ν (LinearMap.range E)
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let π : Module.End K (highSlotSpace slot split.high p) :=
    W.subtype.comp (Submodule.projectionOnto W C hWC)
  have hidem : π.comp π = π := by
    apply LinearMap.ext; intro u
    change (Submodule.projectionOnto W C hWC
      ((Submodule.projectionOnto W C hWC u).1)).1 = (Submodule.projectionOnto W C hWC u).1
    rw [Submodule.projectionOnto_apply_left hWC]
  have hproj : LinearMap.range π = W := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact (Submodule.projectionOnto W C hWC u).2
    · intro w hw
      refine ⟨w, ?_⟩
      change (Submodule.projectionOnto W C hWC (⟨w, hw⟩ : W).1).1 = w
      rw [Submodule.projectionOnto_apply_left hWC]
  obtain ⟨secE, hsecE⟩ :=
    LinearMap.exists_rightInverse_of_surjective E.rangeRestrict
      (LinearMap.range_eq_top.mpr (fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩))
  let νπ : highSlotSpace slot split.high p →ₗ[K] LinearMap.range E :=
    { toFun := fun u => ⟨ν (π u), (Submodule.projectionOnto W C hWC u).2⟩
      map_add' := fun u₁ u₂ => Subtype.ext (by
        change ν (π (u₁ + u₂)) = ν (π u₁) + ν (π u₂)
        rw [map_add, map_add])
      map_smul' := fun c u => Subtype.ext (by
        change ν (π (c • u)) = c • ν (π u)
        rw [map_smul, map_smul]) }
  let Hlift : highSlotSpace slot split.high p →ₗ[K] highPre a split.D1 p hp_le := secE.comp νπ
  have hsec : E.comp Hlift = ν.comp π := by
    apply LinearMap.ext; intro u
    have h1 := congrArg (fun f => (f (νπ u)).1) hsecE
    exact h1
  let B : HighData K n ι L n2 slot p ℓ hp he a :=
    { order := ord
      split := split
      valid_p := ⟨hp_le,ordinary_pi_surjective _⟩
      valid_p1 := ⟨show p+1 ≤ n by omega,ordinary_pi_surjective _⟩
      valid_ell := ⟨hℓ_le,ordinary_pi_surjective _⟩
      π := π
      Hlift := Hlift
      idem := hidem
      proj := hproj
      sec := hsec
      actPack := actions L n2 hp he
      rec_p := recover ht n2 p hp_le
      rec_p1 := recover ht n2 (p+1) (by omega) }
  -- Here the high positions are consecutive, giving exact equality.
  have hbound1 :
      (∑ i ∈ split.high, vInc a (ord.beforeEl i) i p hp_le) =
        Module.finrank K (LinearMap.range E) := by
    let xs := ord.inducedList (split.high)
    have hxs_set : xs.toFinset = split.high := ord.inducedList_toFinset (split.high)
    have hxs_nd : xs.Nodup := ord.inducedList_nodup (split.high)
    have hE_eq : Module.finrank K (LinearMap.range E) =
        Module.finrank K (LinearMap.range ((evalMap a xs.toFinset p hp_le).domRestrict
          (highPre a split.D1 p hp_le))) := by
      have hker : LinearMap.ker E =
          LinearMap.ker ((evalMap a xs.toFinset p hp_le).domRestrict (highPre a split.D1 p hp_le)) := by
        ext ⟨x, hx⟩
        change x ∈ LinearMap.ker (slot.readEval a (split.high) p hp_le) ↔
          x ∈ LinearMap.ker (evalMap a xs.toFinset p hp_le)
        rw [hxs_set, slot.ker_evalMap_eq_ker_readEval]
      have h1 := LinearMap.finrank_range_add_finrank_ker E
      have h2 := LinearMap.finrank_range_add_finrank_ker
        ((evalMap a xs.toFinset p hp_le).domRestrict (highPre a split.D1 p hp_le))
      have h1' : Module.finrank K (LinearMap.range E) +
          Module.finrank K (LinearMap.ker ((evalMap a xs.toFinset p hp_le).domRestrict (highPre a split.D1 p hp_le))) =
          Module.finrank K (highPre a split.D1 p hp_le) := by
        rw [← hker]
        exact h1
      omega
    rw [hE_eq, stepRank_list_eval a p hp_le (highPre a split.D1 p hp_le) xs]
    -- Compare each step against `vInc a (ord.beforeEl (xs.get k))`
    have hsum_xs :
        (∑ i ∈ split.high, vInc a (ord.beforeEl i) i p hp_le) =
        ∑ k ∈ (Finset.range xs.length).attach,
          vInc a (ord.beforeEl (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩))
            (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) p hp_le := by
      rw [← hxs_set]
      let eFin : Fin xs.length ≃ ↥xs.toFinset :=
        Equiv.ofBijective
          (fun k => ⟨xs.get k, List.mem_toFinset.mpr (List.get_mem xs k)⟩)
          ⟨fun a b h => (List.nodup_iff_injective_get.mp hxs_nd) (congrArg Subtype.val h),
           fun ⟨y, hy⟩ => by
             obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
             exact ⟨k, Subtype.ext hk⟩⟩
      rw [← Finset.sum_coe_sort xs.toFinset (fun i => vInc a (ord.beforeEl i) i p hp_le)]
      rw [← Equiv.sum_comp eFin]
      have h2 :
          (∑ k : Fin xs.length, vInc a (ord.beforeEl (xs.get k)) (xs.get k) p hp_le) =
          ∑ k ∈ (Finset.range xs.length).attach,
            vInc a (ord.beforeEl (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) p hp_le := by
        let eR : Fin xs.length ≃ ↥(Finset.range xs.length) :=
          { toFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
            invFun := fun k => ⟨k.1, Finset.mem_range.mp k.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Equiv.sum_comp eR
          (fun k : ↥(Finset.range xs.length) =>
            vInc a (ord.beforeEl (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) p hp_le)
      exact h2
    rw [hsum_xs]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    set i := xs.get ⟨k.1, Finset.mem_range.mp k.2⟩
    have hi_high : i ∈ split.high := by
      rw [← hxs_set]; exact List.mem_toFinset.mpr (List.get_mem xs _)
    have hi_H : i ∈ split.H := subhi hi_high
    have hsub_pre : split.D1 ∪ (xs.take k.1).toFinset ⊆ ord.beforeEl i := by
      intro y hy
      rw [IndexOrder.mem_beforeEl_iff]
      rcases Finset.mem_union.mp hy with hyD1 | hyTake
      · exact split.order_D1_H y hyD1 i hi_H
      · exact inducedList_take_lt ord (split.high) (Finset.mem_range.mp k.2)
          (List.mem_toFinset.mp hyTake)
    have hker_sub :
        LinearMap.ker (evalMap a (ord.beforeEl i) p hp_le) ≤
        highPre a split.D1 p hp_le ⊓ LinearMap.ker (evalMap a (xs.take k.1).toFinset p hp_le) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · funext ⟨y, hy⟩
        exact congrFun hx ⟨y, hsub_pre (Finset.mem_union_left _ hy)⟩
      · funext ⟨y, hy⟩
        exact congrFun hx ⟨y, hsub_pre (Finset.mem_union_right _ hy)⟩
    have hrange_le :
        LinearMap.range ((singleMap a i p hp_le).domRestrict
          (LinearMap.ker (evalMap a (ord.beforeEl i) p hp_le))) ≤
        LinearMap.range ((singleMap a i p hp_le).domRestrict
          (highPre a split.D1 p hp_le ⊓ LinearMap.ker (evalMap a (xs.take k.1).toFinset p hp_le))) := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, hker_sub hx⟩, rfl⟩
    refine le_antisymm (Submodule.finrank_mono hrange_le) ?_
    apply Submodule.finrank_mono
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    refine ⟨⟨x,?_⟩,rfl⟩
    funext ⟨y,hy⟩
    rw [IndexOrder.mem_beforeEl_iff] at hy
    have hyA : y ∈ split.D1 ∪ split.H := by
      by_contra h
      exact lt_asymm hy (split.order_A1_rest i (Finset.mem_union_right _ hi_H) y h)
    rcases Finset.mem_union.mp hyA with hyD|hyH
    · exact congrFun hx.1 ⟨y,hyD⟩
    rw [← split.split_union] at hyH
    rcases Finset.mem_union.mp hyH with hyv|hyl
    · exact congrFun hx.2 ⟨y,List.mem_toFinset.mpr
        (mem_inducedList_take_of_lt ord split.high (Finset.mem_range.mp k.2) hyv hy)⟩
    · exact (lt_asymm hy (ordered i hi_high y hyl)).elim
  -- Bound 2: `dim (ker B.π) ≤ θ_α`
  have hbound2 : Module.finrank K (LinearMap.ker B.π) ≤ θ := by
    have hker_eq : Module.finrank K (LinearMap.ker B.π) + Module.finrank K (LinearMap.range E) =
        Module.finrank K (highQuotSpace slot split.high p) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker B.π
      rw [hproj] at h1
      dsimp only [B] at h1
      have hν_sur : Function.Surjective ν := highNu_surjective slot split.high p
      have h2 := LinearMap.finrank_range_add_finrank_ker ν
      rw [LinearMap.range_eq_top.mpr hν_sur, finrank_top] at h2
      have h3 := LinearMap.finrank_range_add_finrank_ker (ν.domRestrict W)
      have hrgW : LinearMap.range (ν.domRestrict W) = LinearMap.range E := by
        apply le_antisymm
        · rintro _ ⟨⟨u, hu⟩, rfl⟩; exact hu
        · intro y hy
          obtain ⟨u, hu⟩ := hν_sur y
          exact ⟨⟨u, by change ν u ∈ LinearMap.range E; rw [hu]; exact hy⟩, hu⟩
      have hkerW : Module.finrank K (LinearMap.ker (ν.domRestrict W)) =
          Module.finrank K (LinearMap.ker ν) := by
        let eK : LinearMap.ker (ν.domRestrict W) ≃ₗ[K] LinearMap.ker ν :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, by change ν x.1 ∈ LinearMap.range E; rw [x.2]; exact Submodule.zero_mem _⟩, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq eK
      rw [hrgW, hkerW] at h3
      change Module.finrank K (LinearMap.ker π) + Module.finrank K (LinearMap.range E) = _
      omega
    have hQ_le : Module.finrank K (highQuotSpace slot split.high p) ≤
        ∑ i ∈ split.high, Cbin n p := by
      rw [Module.finrank_pi_fintype,
        Finset.sum_coe_sort (split.high) (fun i => Module.finrank K (slot.Qi i p))]
      exact Finset.sum_le_sum (fun i _ => slot.Htrue_le_Cbin i p hp_le)
    have hdiff_le : Module.finrank K (LinearMap.ker B.π) ≤
        ∑ i ∈ split.high, (Cbin n p - vInc a (ord.beforeEl i) i p hp_le) := by
      have hsum_add :
          (∑ i ∈ split.high, (Cbin n p - vInc a (ord.beforeEl i) i p hp_le)) +
          (∑ i ∈ split.high, vInc a (ord.beforeEl i) i p hp_le) =
          ∑ i ∈ split.high, Cbin n p := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Nat.sub_add_cancel (slot.vInc_le_Cbin a (ord.beforeEl i) i p hp_le)
      omega
    refine le_trans hdiff_le ?_
    have hhigh_min :
        (∑ i ∈ split.high, (Cbin n p - vInc a (ord.beforeEl i) i p hp_le)) =
        ∑ i ∈ split.high,
          min (vInc a (ord.beforeEl i) i p hp_le) (Cbin n p - vInc a (ord.beforeEl i) i p hp_le) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hgt : Cbin n p < 2 * vInc a (ord.beforeEl i) i p hp_le := (split.high_def i (subhi hi)).mp hi
      rw [min_eq_right (by omega)]
    rw [hhigh_min]
    exact Finset.sum_le_sum_of_subset subhi
  -- Bound 3: `dim (highErr ...) ≤ J_* * θ_α + ∑_{low} b_{i, ℓ} + q_α`
  have hbound3 :
      Module.finrank K (highErr slot a B.split.D1 B.split.high p ℓ hp he B.π) ≤
        Jstar K n (by omega) * θ +
          (∑ i ∈ split.low, bInc a (ord.beforeEl i) i ℓ hℓ_le) +
          q := by
    let Serr : Submodule K (evalSpace K n a.tagged ℓ) :=
      LinearMap.ker (evalMap a split.D1 ℓ hℓ_le) ⊓
      LinearMap.ker (targetMap a ℓ hℓ_le) ⊓
      Submodule.comap
        ((slot.readEval a (split.high) (p + 2) (by omega)).comp (evalSpaceCast hp.symm).toLinearMap)
        (highQuadImage slot (split.high) p B.π)
    have herr_eq : Module.finrank K (highErr slot a B.split.D1 B.split.high p ℓ hp he B.π) =
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr)) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ((fullTupleMap a ℓ hℓ_le).domRestrict Serr)
      have h2 := LinearMap.finrank_range_add_finrank_ker ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr)
      have hker : LinearMap.ker ((fullTupleMap a ℓ hℓ_le).domRestrict Serr) =
          LinearMap.ker ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr) := by
        ext ⟨x, hx⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, funext_iff, Pi.zero_apply]
        exact ⟨fun h ⟨i, _⟩ => h i, fun h i => h ⟨i, Finset.mem_univ i⟩⟩
      have hmap : Submodule.map (fullTupleMap a ℓ hℓ_le) Serr =
          LinearMap.range ((fullTupleMap a ℓ hℓ_le).domRestrict Serr) := by
        ext y; simp [Submodule.mem_map]
      change Module.finrank K (Submodule.map (fullTupleMap a ℓ hℓ_le) Serr) = _
      rw [hmap]
      rw [hker] at h1
      omega
    rw [herr_eq]
    -- Step 3a: Quotient out `high` via `highQuadImage_finrank_le`
    let T_hi : evalSpace K n a.tagged ℓ →ₗ[K] highQuotSpace slot (split.high) (p + 2) :=
      (slot.readEval a (split.high) (p + 2) (by omega)).comp (evalSpaceCast hp.symm).toLinearMap
    let S1 : Submodule K (evalSpace K n a.tagged ℓ) := Serr ⊓ LinearMap.ker T_hi
    have hstep_hi :
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr)) ≤
        Module.finrank K (LinearMap.range (T_hi.domRestrict Serr)) +
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S1)) := by
      have h1 := stepRank T_hi Serr
      have h2 := stepRank (evalMap a Finset.univ ℓ hℓ_le) Serr
      have h3 := stepRank (evalMap a Finset.univ ℓ hℓ_le) S1
      have hinf_le : S1 ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) ≤
          Serr ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) :=
        inf_le_inf_right _ inf_le_left
      have hfin := Submodule.finrank_mono hinf_le
      change Module.finrank K Serr = Module.finrank K (LinearMap.range (T_hi.domRestrict Serr)) +
        Module.finrank K S1 at h1
      omega
    have hThi_le : Module.finrank K (LinearMap.range (T_hi.domRestrict Serr)) ≤
        Jstar K n (by omega) * θ := by
      have hsub : LinearMap.range (T_hi.domRestrict Serr) ≤ highQuadImage slot (split.high) p B.π := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        exact hx.2
      calc Module.finrank K (LinearMap.range (T_hi.domRestrict Serr))
          ≤ Module.finrank K (highQuadImage slot (split.high) p B.π) := Submodule.finrank_mono hsub
        _ ≤ Jstar K n (by omega) * Module.finrank K (LinearMap.ker B.π) :=
            highQuadImage_finrank_le slot (split.high) p B.π
        _ ≤ Jstar K n (by omega) * θ := Nat.mul_le_mul_left _ hbound2
    have hS1_sub : S1 ≤ LinearMap.ker (evalMap a (split.D1 ∪ split.high) ℓ hℓ_le) ⊓
        LinearMap.ker (targetMap a ℓ hℓ_le) := by
      intro x hx
      refine ⟨?_, hx.1.1.2⟩
      funext ⟨e, he⟩
      rcases Finset.mem_union.mp he with heD1 | heH
      · exact congrFun hx.1.1.1 ⟨e, heD1⟩
      · have hker_T : x ∈ LinearMap.ker T_hi := hx.2
        have hker_eval : x ∈ LinearMap.ker (evalMap a (split.high) ℓ hℓ_le) :=
          ker_readEval_cast slot a (split.high) hp (by omega) hℓ_le x hker_T
        exact congrFun hker_eval ⟨e, heH⟩
    -- Step 3b: Quotient out `low` in original `ord` order
    let ys := ord.inducedList (split.low)
    have hys_set : ys.toFinset = split.low := ord.inducedList_toFinset (split.low)
    have hys_nd : ys.Nodup := ord.inducedList_nodup (split.low)
    let S2 : Submodule K (evalSpace K n a.tagged ℓ) := S1 ⊓ LinearMap.ker (evalMap a ys.toFinset ℓ hℓ_le)
    have hstep_lo :
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S1)) ≤
        Module.finrank K (LinearMap.range ((evalMap a ys.toFinset ℓ hℓ_le).domRestrict S1)) +
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S2)) := by
      have h1 := stepRank (evalMap a ys.toFinset ℓ hℓ_le) S1
      have h2 := stepRank (evalMap a Finset.univ ℓ hℓ_le) S1
      have h3 := stepRank (evalMap a Finset.univ ℓ hℓ_le) S2
      have hfin := Submodule.finrank_mono
        (show S2 ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) ≤
          S1 ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) from inf_le_inf_right _ inf_le_left)
      change Module.finrank K S1 =
        Module.finrank K (LinearMap.range ((evalMap a ys.toFinset ℓ hℓ_le).domRestrict S1)) +
        Module.finrank K S2 at h1
      omega
    have hlo_le : Module.finrank K (LinearMap.range ((evalMap a ys.toFinset ℓ hℓ_le).domRestrict S1)) ≤
        ∑ i ∈ split.low, bInc a (ord.beforeEl i) i ℓ hℓ_le := by
      rw [stepRank_list_eval a ℓ hℓ_le S1 ys]
      have hsum_ys :
          (∑ i ∈ split.low, bInc a (ord.beforeEl i) i ℓ hℓ_le) =
          ∑ k ∈ (Finset.range ys.length).attach,
            bInc a (ord.beforeEl (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩) ℓ hℓ_le := by
        rw [← hys_set]
        let eFin : Fin ys.length ≃ ↥ys.toFinset :=
          Equiv.ofBijective
            (fun k => ⟨ys.get k, List.mem_toFinset.mpr (List.get_mem ys k)⟩)
            ⟨fun a b h => (List.nodup_iff_injective_get.mp hys_nd) (congrArg Subtype.val h),
             fun ⟨y, hy⟩ => by
               obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
               exact ⟨k, Subtype.ext hk⟩⟩
        rw [← Finset.sum_coe_sort ys.toFinset (fun i => bInc a (ord.beforeEl i) i ℓ hℓ_le),
          ← Equiv.sum_comp eFin]
        let eR : Fin ys.length ≃ ↥(Finset.range ys.length) :=
          { toFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
            invFun := fun k => ⟨k.1, Finset.mem_range.mp k.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Equiv.sum_comp eR
          (fun k : ↥(Finset.range ys.length) =>
            bInc a (ord.beforeEl (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩) ℓ hℓ_le)
      rw [hsum_ys]
      refine Finset.sum_le_sum (fun k _ => ?_)
      set i := ys.get ⟨k.1, Finset.mem_range.mp k.2⟩
      have hi_low : i ∈ split.low := by
        rw [← hys_set]; exact List.mem_toFinset.mpr (List.get_mem ys _)
      have hi_H : i ∈ split.H := sublo hi_low
      have hpre_sub : ord.beforeEl i ⊆ split.D1 ∪ split.high ∪ (ys.take k.1).toFinset := by
        intro y hy
        rw [IndexOrder.mem_beforeEl_iff] at hy
        have hyA1 : y ∈ split.D1 ∪ split.H := by
          by_contra hnot
          have hgt := split.order_A1_rest i (Finset.mem_union_right _ hi_H) y hnot
          exact lt_asymm hy hgt
        rcases Finset.mem_union.mp hyA1 with hyD1 | hyH
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyD1)
        · have hyHL : y ∈ split.high ∪ split.low := by
            rw [split.split_union]; exact hyH
          rcases Finset.mem_union.mp hyHL with hyHi | hyLo
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hyHi)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
              (mem_inducedList_take_of_lt ord (split.low) (Finset.mem_range.mp k.2) hyLo hy))
      have hsub_dom :
          S1 ⊓ LinearMap.ker (evalMap a (ys.take k.1).toFinset ℓ hℓ_le) ≤
          LinearMap.ker (evalMap a (ord.beforeEl i) ℓ hℓ_le) ⊓
            LinearMap.ker (targetMap a ℓ hℓ_le) := by
        intro x hx
        have hx1 := hS1_sub hx.1
        refine ⟨?_, hx1.2⟩
        funext ⟨y, hy⟩
        have hy' := hpre_sub hy
        rcases Finset.mem_union.mp hy' with hyDH | hyTake
        · exact congrFun hx1.1 ⟨y, hyDH⟩
        · exact congrFun hx.2 ⟨y, hyTake⟩
      have hrg :
          LinearMap.range ((singleMap a i ℓ hℓ_le).domRestrict
            (S1 ⊓ LinearMap.ker (evalMap a (ys.take k.1).toFinset ℓ hℓ_le))) ≤
          LinearMap.range ((singleMap a i ℓ hℓ_le).domRestrict
            (LinearMap.ker (evalMap a (ord.beforeEl i) ℓ hℓ_le) ⊓
              LinearMap.ker (targetMap a ℓ hℓ_le))) := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        exact ⟨⟨x, hsub_dom hx⟩, rfl⟩
      exact Submodule.finrank_mono hrg
    -- Step 3c: Remaining kernel kills `A₁` and `P`, so has rank `≤ q_α`
    have hS2_le : Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S2)) ≤
        q := by
      have hS2_sub : S2 ≤ LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓
          LinearMap.ker (targetMap a ℓ hℓ_le) := by
        intro x hx
        have hx1 := hS1_sub hx.1
        refine ⟨?_, hx1.2⟩
        funext ⟨y, hy⟩
        rcases Finset.mem_union.mp hy with hyD1 | hyH
        · exact congrFun hx1.1 ⟨y, Finset.mem_union_left _ hyD1⟩
        · have hyHL : y ∈ split.high ∪ split.low := by
            rw [split.split_union]; exact hyH
          rcases Finset.mem_union.mp hyHL with hyHi | hyLo
          · exact congrFun hx1.1 ⟨y, Finset.mem_union_right _ hyHi⟩
          · exact congrFun hx.2 ⟨y, by rw [hys_set]; exact hyLo⟩
      have hrg_le :
          Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S2)) ≤
          Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict
            (LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓ LinearMap.ker (targetMap a ℓ hℓ_le)))) := by
        apply Submodule.finrank_mono
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        exact ⟨⟨x, hS2_sub hx⟩, rfl⟩
      have hq_eq :
          Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict
            (LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓ LinearMap.ker (targetMap a ℓ hℓ_le)))) =
          q := by
        let SP := LinearMap.ker (targetMap a ℓ hℓ_le)
        have h1 := stepRank (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) SP
        have h2 := stepRank (evalMap a Finset.univ ℓ hℓ_le) SP
        have h3 := stepRank (evalMap a Finset.univ ℓ hℓ_le)
          (LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓ SP)
        have hcomm : SP ⊓ LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) =
            LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓ SP := inf_comm _ _
        have hinf : (LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓ SP) ⊓
            LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) =
            SP ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) := by
          ext x
          simp only [Submodule.mem_inf, LinearMap.mem_ker, funext_iff]
          constructor
          · rintro ⟨⟨_, hP⟩, hM⟩; exact ⟨hP, hM⟩
          · rintro ⟨hP, hM⟩; exact ⟨⟨fun ⟨e, _⟩ => hM ⟨e, Finset.mem_univ e⟩, hP⟩, hM⟩
        rw [hcomm] at h1
        have h3' : Module.finrank K ↥(LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓ SP) =
            Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict
              (LinearMap.ker (evalMap a (split.D1 ∪ split.H) ℓ hℓ_le) ⊓ LinearMap.ker (targetMap a ℓ hℓ_le)))) +
            Module.finrank K ↥(SP ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le)) := by
          rw [← hinf]
          exact h3
        change _ = kRank a (split.D1 ∪ split.H) ℓ hℓ_le + _ at h1
        change _ = kRank a Finset.univ ℓ hℓ_le + _ at h2
        change _ = kRank a Finset.univ ℓ hℓ_le - kRank a (split.D1 ∪ split.H) ℓ hℓ_le
        omega
      omega
    omega
  exact ⟨B, rfl, rfl, rfl, rfl, rfl, hbound1, hbound2, hbound3⟩
end PermExit1P3C.Scalar
