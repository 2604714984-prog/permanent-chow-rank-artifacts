module

public import PermR90P5Border.AxisBlock
public import PermR90P5Border.GraphDifference

/-! Rank accounting in the pure and mixed quadratic blocks on one arc. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module LinearMap Finset Expansion IsLocalRing Cubic

section Linear
variable {k V P Q : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

theorem map_rank (E : Submodule k V) (f : V →ₗ[k] P) :
    finrank k (E.map f) + finrank k ↥(E ⊓ ker f) = finrank k E := by
  have h := restricted_rank f E
  rw [domRestrict, range_comp, Submodule.range_subtype] at h
  exact h

theorem quotient_rank (E W : Submodule k V) (f : V →ₗ[k] P) (hf : W ≤ ker f) :
    finrank k (E.map f) ≤ leak E W := by
  have hi := Submodule.finrank_mono (inf_le_inf (le_refl E) hf)
  have h₁ := map_rank E f
  have h₂ := leak_hit E W
  unfold hit at h₂
  omega

theorem disjoint_charge (E W : Submodule k V) (f : V →ₗ[k] P) (g : V →ₗ[k] Q)
    (hf : W ≤ ker f) (hg : W ≤ ker g)
    (hs : ∀ x ∈ E, ∃ y ∈ E, f y = f x ∧ g y = 0) :
    finrank k (E.map g) ≤ leak E W - finrank k (E.map f) := by
  let N := E ⊓ ker f
  have hle : E.map g ≤ N.map g := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he,hg'⟩ := hs x hx
    exact ⟨x-y,⟨E.sub_mem hx hy,mem_ker.mpr (by rw [map_sub,he,sub_self])⟩,
      by rw [map_sub,hg',sub_zero]⟩
  refine (Submodule.finrank_mono hle).trans ((quotient_rank N W g hg).trans ?_)
  have hi : hit N W = hit E W := by rw [hit,hit,show N = E ⊓ ker f from rfl,inf_assoc,inf_eq_right.mpr hf]
  have h₁ := map_rank E f
  have h₂ := leak_hit E W
  have h₃ := leak_hit N W
  rw [hi] at h₃
  change finrank k (E.map f) + finrank k N = _ at h₁
  omega

end Linear

variable {k F K : Type*} [Field k] [Field F] [Field K] {T : Table F 5 15} {O : ValuationSubring F}
    {I : Finset (Fin 15)} {swap : Bool} {a : Fin 5}

theorem same_zero (k : Type*) [Field k] (swap : Bool) (a : Fin 5) :
    polarW k 5 2 ≤ ker (block k swap a a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  apply mem_ker.mpr
  funext i j
  rw [block_apply,Quad.board_coeff,ite_eq_right]
  · rfl
  intro h
  cases swap
  · have hr : p.1.val = {a,a} := h.1
    simpa [hr] using p.1.property
  · have hc : p.2.val = {a,a} := h.2
    simpa [hc] using p.2.property

theorem mixed_zero (k : Type*) [Field k] (swap : Bool) (r a : Fin 5) :
    polarW k 5 2 ≤ ker ((Mixed.edges k).mkQ.comp (block k swap r a)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  rw [SetLike.mem_coe,mem_ker,comp_apply,← mem_ker,Submodule.ker_mkQ]
  apply Mixed.mem_edges.mpr
  constructor
  · intro i
    rw [block_apply,Quad.board_coeff,ite_eq_right]
    intro h
    cases swap
    · have hc : p.2.val = {i,i} := h.2
      simpa [hc] using p.2.property
    · have hr : p.1.val = {i,i} := h.1
      simpa [hr] using p.1.property
  · intro i j
    rw [block_apply,block_apply,Quad.board_coeff,Quad.board_coeff]
    cases swap <;> simp [cell,pair_comm i j]

theorem S_upper (T : Table F 5 15) (O : ValuationSubring F) (I : Finset (Fin 15))
    (swap : Bool) (a : Fin 5) :
    finrank (ResidueField O) (S T O I swap a) ≤ loss T O 2 I :=
  quotient_rank _ _ _ (same_zero _ _ _)

def PureSplit (T : Table F 5 15) (O : ValuationSubring F) (I : Finset (Fin 15))
    (swap : Bool) (a : Fin 5) : Prop :=
  ∀ f ∈ batch T O 2 I, ∃ y ∈ batch T O 2 I,
    block (ResidueField O) swap a a y = block (ResidueField O) swap a a f ∧
    ∀ r, r ≠ a → ∀ s, block (ResidueField O) swap r s y = 0

theorem mixed_bound (hs : PureSplit T O I swap a) {r : Fin 5} (hr : r ≠ a) :
    leak ((batch T O 2 I).map (block (ResidueField O) swap r a)) (Mixed.edges (ResidueField O)) ≤
      loss T O 2 I - finrank (ResidueField O) (S T O I swap a) := by
  rw [leak,← Submodule.map_comp]
  apply disjoint_charge _ _ _ _ (same_zero _ _ _) (mixed_zero _ _ _ _)
  intro x hx
  obtain ⟨y,hy,he,hz⟩ := hs x hx
  exact ⟨y,hy,he,by rw [comp_apply,hz _ hr,map_zero]⟩

theorem repeat_bound (hs : PureSplit T O I swap a) {r : Fin 5} (hr : r ≠ a) :
    finrank (ResidueField O) ((batch T O 2 I).map (block (ResidueField O) swap r r)) ≤
      loss T O 2 I - finrank (ResidueField O) (S T O I swap a) := by
  apply disjoint_charge _ _ _ _ (same_zero _ _ _) (same_zero _ _ _)
  intro x hx
  obtain ⟨y,hy,he,hz⟩ := hs x hx
  exact ⟨y,hy,he,hz _ hr _⟩

section Polarization

open Quad

theorem generic_symmetric (T : Table F 5 15) (I : Finset (Fin 15)) {f : Grid 5 → F}
    (hf : f ∈ genericBatch T 2 I) (g h : Cell 5) : coeff F g h f = coeff F h g f := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,hx]
  | mem x hx =>
    obtain ⟨⟨i,s⟩,rfl⟩ := hx
    obtain ⟨j,k,hjk,he⟩ := card_eq_two.mp s.property
    dsimp only
    rw [he,product_coeff _ hjk,product_coeff _ hjk]
    ring

theorem batch_symmetric {f : Grid 5 → ResidueField O} (hf : f ∈ batch T O 2 I)
    (g h : Cell 5) :
    coeff (ResidueField O) g h f = coeff (ResidueField O) h g f := by
  obtain ⟨v,hv,rfl⟩ := hf
  rw [← map_coeff,← map_coeff]
  apply congrArg
  apply O.subtype_injective
  rw [map_coeff,map_coeff]
  exact generic_symmetric T I hv g h

theorem S_symm {H : Mixed.Q (ResidueField O)} (hH : H ∈ S T O I swap a) (i j : Fin 5) :
    H i j = H j i := by
  obtain ⟨f,hf,rfl⟩ := hH
  exact batch_symmetric hf _ _

theorem batch_restore {f : Grid 5 → ResidueField O} (hf : f ∈ batch T O 2 I) :
    Quad.restore (Quad.probe (ResidueField O) f) = (12 : ResidueField O) • f := by
  obtain ⟨v,hv,rfl⟩ := hf
  have eq : Quad.restore (Quad.probe O v) = (12 : O) • v := by
    funext i
    apply O.subtype_injective
    have h₁ := congrFun (Quad.map_restore O.subtype (Quad.probe O v)) i
    rw [Quad.map_probe,restore_probe_generic T I (show (fun i => O.subtype (v i)) ∈ genericBatch T 2 I from hv)] at h₁
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat,ValuationSubring.subtype_apply] using h₁
  rw [← Quad.map_probe,← Quad.map_restore,eq]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat]

theorem batch_read_back {y : Quad.Query → ResidueField O}
    (hy : y ∈ special O (residue O) residue_surjective ((genericBatch T 2 I).map (Quad.probe F))) :
    Quad.probe (ResidueField O) (restore y) = (12 : ResidueField O) • y := by
  obtain ⟨v,⟨x,hx,he⟩,rfl⟩ := hy
  have eq : Quad.probe O (restore v) = (12 : O) • v := by
    funext q
    apply O.subtype_injective
    have h₁ := congrFun (Quad.map_probe O.subtype (restore v)) q
    rw [map_restore, ← show Quad.probe F x = (fun i => O.subtype (v i)) from he,
      restore_probe_generic T I hx,map_smul,he] at h₁
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat,ValuationSubring.subtype_apply] using h₁
  rw [← map_restore,← Quad.map_probe,eq]
  funext q
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat]

theorem unsupported {i : Fin 15} (G : PlaneGraph T O i (U swap a))
    {g : Cell 5} (hg : g ∉ U swap a) (b : Cell 5) {f : Grid 5 → ResidueField O}
    (hf : f ∈ batch T O 2 {i}) : coeff (ResidueField O) g b f = 0 := by
  let l : Cell 5 → O := fun c => if c = b then 1 else 0
  have he (c : Cell 5) : residue O (l c) = if c = b then 1 else 0 := by
    simp [l,apply_ite (residue O)]
  rw [← contract_single]
  simp_rw [← GraphDelta.ann_reduce G g, ← he]
  apply discard _ _ _ hf
  intro j hj
  rw [mem_singleton] at hj
  subst j
  exact Or.inl fun t => GraphDelta.ann_vanish G hg _ (mem_planes (mem_singleton_self _) t)

end Polarization

set_option maxRecDepth 3200 in
theorem single_injective [CharZero (ResidueField O)] {i : Fin 15}
    (G : PlaneGraph T O i (U swap a)) :
    batch T O 2 {i} ⊓ ker (block (ResidueField O) swap a a) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro f ⟨hf,hf'⟩
  have hb := mem_ker.mp hf'
  have hz : Quad.probe (ResidueField O) f = 0 := by
    funext q
    rw [Quad.probe_apply,Pi.zero_apply]
    by_cases hq : q.1 ∈ U swap a
    · by_cases hq' : q.2 ∈ U swap a
      · obtain ⟨j,_,hj⟩ := mem_image.mp hq
        obtain ⟨l,_,hl⟩ := mem_image.mp hq'
        rw [← hj,← hl]
        exact congrFun (congrFun hb j) l
      rw [batch_symmetric hf]
      exact unsupported G hq' _ hf
    exact unsupported G hq _ hf
  have he := batch_restore hf
  rw [hz,show Quad.restore (0 : Quad.Query → ResidueField O) = 0 by funext; simp [Quad.restore]] at he
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem S_lower [CharZero (ResidueField O)] (G : ∀ i, PlaneGraph T O i (U swap a))
    (I : Finset (Fin 15)) (h : FreeFactors K T) (hi : I.Nonempty) :
    10 ≤ finrank (ResidueField O) (S T O I swap a) := by
  obtain ⟨i,hi⟩ := hi
  have hh := map_rank (batch T O 2 {i}) (block (ResidueField O) swap a a)
  rw [single_injective (G i),finrank_bot,add_zero,batch,finrank_special,
    batch_full T h _ (by simp) (by decide),card_singleton,one_mul] at hh
  exact (show 10 = finrank (ResidueField O) (S T O {i} swap a) from hh.symm).le.trans
    (Submodule.finrank_mono (Submodule.map_mono
      (batch_mono T O 2 (singleton_subset_iff.mpr hi))))

theorem twist_split {F₀ : Type*} [Field F₀] {O₀ : ValuationSubring F₀}
    (p : SlowParameter O₀ (residue O₀) F) [CharZero (ResidueField p.ring)]
    (u v : Fin 5 → ℕ) (T₀ : Table F₀ 5 15) (I : Finset (Fin 15)) (swap : Bool) (a : Fin 5)
    (hw : ∀ r j, cellWeight u v (cell swap r j) = if r = a then 0 else 1) :
    PureSplit (p.twist u v T₀) p.ring I swap a := by
  intro f hf
  let k := ResidueField p.ring
  let d : ℕ → k := fun j => if j = 0 then 1 else 0
  let z := fun q => d (Quad.pairWeight u v q) * Quad.probe k f q
  have h := Quad.probe_batch _ _ _ hf
  have hz : z ∈ special p.ring (residue p.ring) residue_surjective
      ((genericBatch (p.twist u v T₀) 2 I).map (Quad.probe F)) := by
    rw [p.probe_twist] at h ⊢
    exact p.limit_fixed residue_surjective _ _ d _ h
  let y := (12 : k)⁻¹ • Quad.restore z
  have hy : Quad.probe k y = z := by
    rw [show y = (12 : k)⁻¹ • Quad.restore z from rfl,map_smul,batch_read_back hz,
      inv_smul_smul₀ (by norm_num : (12 : k) ≠ 0)]
  refine ⟨y,Submodule.smul_mem _ _ (Quad.restore_batch _ _ _ hz),?_,?_⟩
  · funext i j
    change Quad.probe k y (cell swap a i,cell swap a j) = _
    rw [hy]
    simp only [z,d,Quad.pairWeight,hw,↓reduceIte,add_zero,one_mul]
    rfl
  · intro r hr s
    funext i j
    change Quad.probe k y (cell swap r i,cell swap s j) = 0
    rw [hy]
    simp [z,d,Quad.pairWeight,hw,hr]

end PermR90P5Border.Bridge.Axis

