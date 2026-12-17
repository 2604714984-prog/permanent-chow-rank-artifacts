module

public import PermR90P5Border.Band
public import PermR90P5Border.OrderLocal
public import PermR90P5Border.AxisCubic
public import PermR90P5Border.AxisLeak

/-! The saturated pullback in quadratic polar coordinates.  Its ambient
lattice is the graph order, with one copy per matrix coordinate. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module LinearMap Finset IsLocalRing Cubic Mixed
variable {F K : Type*} [Field F] [Field K] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))

local notation "κ" => ResidueField O
local notation "A" => Order.Fiber (X G I)
local notation "e" => cell swap a

theorem dim_map_of_ker {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (P : Submodule k V) (f : V →ₗ[k] W)
    (hf : ∀ v ∈ P, f v = 0 → v = 0) :
    finrank k (P.map f) = finrank k P := by
  have h : range (f.domRestrict P) = P.map f := by
    rw [domRestrict,range_comp,Submodule.range_subtype]
  rw [← h]
  apply finrank_range_of_inj
  rw [← ker_eq_bot, ker_eq_bot']
  exact fun x hx => Subtype.ext (hf x.val x.property hx)

def probeSpace (T : Table F 5 15) (J : Finset (Fin 15)) :=
  (genericBatch T 2 J).map (Quad.probe F)

theorem probe_rank [CharZero F] (J : Finset (Fin 15)) :
    finrank F (probeSpace T J) = finrank F (genericBatch T 2 J) := by
  apply dim_map_of_ker
  intro v hv hz
  have hh := Quad.restore_probe_generic T J hv
  rw [hz] at hh
  have h : Quad.restore (0 : Quad.Query → F) = 0 := by ext; simp [Quad.restore]
  exact (smul_eq_zero.mp (hh.symm.trans h)).resolve_left (by norm_num)

theorem probe_equal [CharZero F]
    [CharZero (ResidueField O)] (J : Finset (Fin 15)) :
    (batch T O 2 J).map (Quad.probe κ) =
      special O (residue O) residue_surjective (probeSpace T J) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,hv,rfl⟩
    exact Quad.probe_batch _ _ _ hv
  · rw [finrank_special, probe_rank, ← finrank_special O (residue O) residue_surjective
      (genericBatch T 2 J)]
    have hh : finrank κ ((batch T O 2 J).map (Quad.probe κ)) = finrank κ (batch T O 2 J) := by
      apply dim_map_of_ker
      rintro _ ⟨u,hu,rfl⟩ hz
      have he := Quad.restore_probe_generic T J hu
      change Quad.restore (Quad.probe F (fun i => O.subtype (u i))) = _ at he
      rw [← Quad.map_probe, ← Quad.map_restore] at he
      have ho : Quad.restore (Quad.probe O u) = (12 : O) • u := by
        funext i
        apply O.subtype_injective
        simpa only [Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat,ValuationSubring.subtype_apply]
          using congrFun he i
      rw [← Quad.map_probe] at hz
      have h0 : Quad.restore (0 : Quad.Query → κ) = 0 := by ext; simp [Quad.restore]
      rw [← hz, ← Quad.map_restore,ho] at h0
      funext i
      have hi := congrFun h0 i
      simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat,Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by norm_num)
    exact hh.ge

theorem graph_slot (i : ↥I) (v : Cell 5 → F) (hv : v ∈ planes T {i.val}) (g : Cell 5) :
    v g = ∑ j, Order.ev O (X G I) i (Y G I j g) * v (e j) := by
  have he := congrFun (PlaneGraph.expand O T _ _ (G i.val) v hv) g
  change v g = (∑ u ∈ (univ.image (cell swap a)), v u •
    (fun z => (if z = u then (1 : F) else 0) + ((G i.val).X u z : F))) g at he
  rw [Finset.sum_apply, sum_image] at he
  · refine he.trans (sum_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    unfold Y
    split <;> rfl
  · intro j _ k _ hj
    cases swap <;> simp [cell] at hj <;> exact hj

theorem local_first (i : ↥I) {v : Quad.Query → F} (hv : v ∈ probeSpace T {i.val})
    (g z : Cell 5) :
    v (g,z) = ∑ j, Order.ev O (X G I) i (Y G I j g) * v (e j,z) := by
  obtain ⟨w,hw,rfl⟩ := hv
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨t,ht⟩,s⟩,rfl⟩ := hy
    obtain rfl := mem_singleton.mp ht
    obtain ⟨j,l,hjl,he⟩ := card_eq_two.mp s.property
    simp only [he,Quad.probe_apply,Quad.product_coeff _ hjl]
    rw [graph_slot G I i _ (mem_planes (mem_singleton_self _) j) g,
        graph_slot G I i _ (mem_planes (mem_singleton_self _) l) g]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Pi.add_apply,hx,hy,mul_add,sum_add_distrib]
  | smul c x _ hx =>
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,hx,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def pulled (s : Order.Separated (X G I)) := Order.pull O (X G I) s
  (fun i : ↥I => probeSpace T {i.val})

def extract (swap : Bool) (a : Fin 5) (k B : Type*) [Field k] [CommRing B] [Algebra k B] :
    (Quad.Query → B) →ₗ[k] Q B where
  toFun w j l := w (cell swap a j,cell swap a l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def C (s : Order.Separated (X G I)) :=
  (pulled G I s).map (extract swap a κ A)

variable (s : Order.Separated (X G I))

theorem pull_first {w : Quad.Query → A} (hw : w ∈ pulled G I s)
    (g z : Cell 5) :
    w (g,z) = ∑ j, bar G I j g * w (e j,z) := by
  obtain ⟨u,hu,he⟩ := Order.pull_lift O _ s _ hw
  have eq : u (g,z) = ∑ j, Y G I j g * u (e j,z) := by
    apply Subtype.ext
    funext i
    apply O.subtype_injective
    change Order.ev O (X G I) i (u (g,z)) = Order.ev O (X G I) i (∑ j, Y G I j g * u (e j,z))
    rw [map_sum]
    simp only [map_mul]
    exact local_first G I i (hu i) g z
  have hh := congrArg (Order.red (X G I)) eq
  simp only [map_sum,map_mul,he] at hh
  exact hh

theorem pull_symm {w : Quad.Query → A} (hw : w ∈ pulled G I s) (g z : Cell 5) :
    w (g,z) = w (z,g) := by
  obtain ⟨u,hu,he⟩ := Order.pull_lift O _ s _ hw
  have eq : u (g,z) = u (z,g) := by
    apply Subtype.ext
    funext i
    apply O.subtype_injective
    obtain ⟨v,hv,heq⟩ := hu i
    exact (congrFun heq (g,z)).symm.trans
      ((generic_symmetric T _ hv g z).trans (congrFun heq (z,g)))
  rw [← he, eq, he]

theorem pull_second {w : Quad.Query → A} (hw : w ∈ pulled G I s)
    (g z : Cell 5) :
    w (g,z) = ∑ j, bar G I j z * w (g,e j) := by
  rw [pull_symm G I s hw g z, pull_first G I s hw z g]
  exact sum_congr rfl fun j _ => congrArg _ (pull_symm G I s hw _ _)

theorem C_rank [CharZero F] (h : FreeFactors K T) :
    finrank κ (C G I s) = 10 * I.card := by
  have himp (w) (hw : w ∈ pulled G I s) (hz : extract swap a κ A w = 0) : w = 0 := by
    funext ⟨g,z⟩
    rw [pull_first G I s hw]
    apply sum_eq_zero
    intro j _
    rw [pull_second G I s hw]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro l _
    exact mul_eq_zero_of_right _ (congrFun (congrFun hz j) l)
  rw [C, dim_map_of_ker _ _ himp, pulled, Order.pull_dim]
  have ht (i : ↥I) : finrank F (probeSpace T {i.val}) = 10 := by
    rw [probe_rank,batch_full T h _ (by simp) (by decide),card_singleton]
    decide
  simp [ht,mul_comm]

variable [CharZero F] [CharZero (ResidueField O)]

theorem pull_view {w : Quad.Query → A} (hw : w ∈ pulled G I s) (f : Dual κ A) :
    ∃ v ∈ batch T O 2 I, Quad.probe κ v = (fun q => f (w q)) := by
  obtain ⟨u,hu,he⟩ := Order.pull_lift O _ s _ hw
  suffices (fun q => f (w q)) ∈ (batch T O 2 I).map (Quad.probe κ) from this
  rw [probe_equal]
  simp_rw [← he]
  refine Cubic.dual_mem_special O (Order.generated (X G I)) (Order.red _) (Order.red_ground _)
    _ u (fun i => ?_) f
  obtain ⟨v,hv,hg⟩ := hu i
  refine ⟨v,?_,hg⟩
  have hle : genericBatch T 2 {i.val} ≤ genericBatch T 2 I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,t⟩,rfl⟩
    exact generic_mem T 2 ((singleton_subset_iff.mpr i.property) j.property) t
  exact hle hv

theorem C_over : C G I s ≤ Band.over (S T O I swap a) A := by
  rintro _ ⟨w,hw,rfl⟩ f
  obtain ⟨v,hv,he⟩ := pull_view G I s hw f
  exact ⟨v,hv,funext fun i => funext fun j => congrFun he (e i,e j)⟩

theorem mixed_image {v : Q A} (hv : v ∈ C G I s) (r : Fin 5) (f : Dual κ A) :
    (fun b j => f (∑ i, bar G I i (cell swap r b) * v i j)) ∈
      (batch T O 2 I).map (block κ swap r a) := by
  obtain ⟨w,hw,rfl⟩ := hv
  obtain ⟨y,hy,he⟩ := pull_view G I s hw f
  exact ⟨y,hy,funext fun b => funext fun j =>
    (congrFun he (cell swap r b,e j)).trans (congrArg f (pull_first G I s hw _ _))⟩

theorem repeated_image {v : Q A} (hv : v ∈ C G I s) (r : Fin 5) (f : Dual κ A) :
    (fun b c => f (∑ i, bar G I i (cell swap r b) *
        ∑ j, bar G I j (cell swap r c) * v i j)) ∈
      (batch T O 2 I).map (block κ swap r r) := by
  obtain ⟨w,hw,rfl⟩ := hv
  obtain ⟨y,hy,he⟩ := pull_view G I s hw f
  refine ⟨y,hy,?_⟩
  funext b c
  refine (congrFun he (cell swap r b,cell swap r c)).trans (congrArg f ?_)
  rw [pull_first G I s hw]
  exact sum_congr rfl fun i _ => congrArg _ (pull_second G I s hw _ _)

end PermR90P5Border.Bridge.Axis

