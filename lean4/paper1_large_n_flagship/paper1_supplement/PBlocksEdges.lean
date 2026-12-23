import PBlocksRead

/-! The isolated inputs have a common kernel in general. The transfer
acts on the single block quotient and is independent of the lift. -/
noncomputable section
namespace Paper1.Blocks
open PermExit1 PermExit1.F4_0 MvPolynomial Module LinearMap Finset
open scoped Classical

set_option maxHeartbeats 1400000
universe u v
variable {K : Type u} [Field K] {ι : Type v} {n j : ℕ}

structure Lifts (L : ι → Parent K n) (B : Finset ι) (h : j ≤ n) where
  lift : ∀ b : B, Qi (L b) j h →ₗ[K] Op K n j
  here : ∀ (b : B) x, read (L b) j h (lift b x) = x
  away : ∀ (b : B) x, lift b x ∈ IF L (others B b) j h

variable {L : ι → Parent K n} {B E : Finset ι} {hj : j ≤ n}

def transfer (s : Lifts L B hj) (b : B) (i : ι) :=
  (read (L i) j hj).comp (s.lift b)

def Linked (L : ι → Parent K n) (B : Finset ι) (hj : j ≤ n) (b : B) (i : ι) :=
  ∃ q ∈ IF L (others B b) j hj, read (L i) j hj q ≠ 0

variable [CharZero K]

theorem lifts_exist (direct : Direct L B hj) : Nonempty (Lifts L B hj) := by
  let f (b : B) := (read (L b) j hj).domRestrict (IF L (others B b) j hj)
  have sur (b : B) : range (f b) = ⊤ := by
    apply range_eq_top.mpr
    intro x
    have dis := iSupIndep_def.mp direct b
    rw [rest_eq] at dis
    obtain ⟨q,hq,h⟩ := (isolate_iff _ _ _ _).mp dis x
    exact ⟨⟨q,hq⟩,h⟩
  choose g hg using fun b => (f b).exists_rightInverse_of_surjective (sur b)
  exact ⟨⟨fun b => (IF L (others B b) j hj).subtype.comp (g b),
    fun b x => LinearMap.congr_fun (hg b) x,fun b x => (g b x).property⟩⟩

theorem transfer_eq (s : Lifts L B hj) (eq : IF L B j hj = IF L E j hj)
    (b : B) {i : ι} (hi : i ∈ E) (q : Op K n j) (hq : q ∈ IF L (others B b) j hj) :
    transfer s b i (read (L b) j hj q) = read (L i) j hj q := by
  let x := read (L b) j hj q
  have h : s.lift b x - q ∈ IF L B j hj := by
    apply (zeros _ _ _ _).mpr
    intro k hk
    rw [map_sub,sub_eq_zero]
    by_cases e : k = b.val
    · rw [e,s.here]
    have he : k ∈ others B b := mem_erase.mpr ⟨e,hk⟩
    rw [(zeros _ _ _ _).mp (s.away b x) k he,(zeros _ _ _ _).mp hq k he]
  rw [eq] at h
  have z := (zeros _ _ _ _).mp h i hi
  rw [map_sub,sub_eq_zero] at z
  exact z

theorem linked_iff (s : Lifts L B hj) (eq : IF L B j hj = IF L E j hj)
    (b : B) {i : ι} (hi : i ∈ E) :
    Linked L B hj b i ↔ transfer s b i ≠ 0 := by
  constructor
  · rintro ⟨q,hq,hn⟩ hz
    exact hn (by rw [← transfer_eq s eq b hi q hq,hz]; rfl)
  · intro h
    by_contra he
    apply h
    apply LinearMap.ext
    intro x
    by_contra hn
    exact he ⟨s.lift b x,s.away b x,hn⟩

theorem transfer_invariant (s t : Lifts L B hj) (eq : IF L B j hj = IF L E j hj)
    (b : B) {i : ι} (hi : i ∈ E) : transfer s b i = transfer t b i := by
  apply LinearMap.ext
  intro x
  have h := transfer_eq s eq b hi _ (t.away b x)
  rw [t.here] at h
  exact h

variable {n3 : 3 ≤ n} {step : j+2 ≤ n}

theorem edge_iso [Fintype ι] (full : Full L n3 E) (first : First L n3 E j step)
    (basis : MaximalBlocks L B hj E) (s : Lifts L B hj) (b : B) {i : ι} (hi : i ∈ E)
    (edge : Linked L B hj b i) : Function.Bijective (transfer s b i) := by
  let A := others B b
  let f := (read (L i) j hj).domRestrict (IF L A j hj)
  obtain ⟨q,hq,ne⟩ := edge
  have out : i ∉ A := fun e => ne ((zeros _ _ _ _).mp hq i e)
  have sub : A ⊆ E := (erase_subset _ _).trans basis.sub
  have hd : finrank K (Qi (L i) j hj) = n.choose j := full_rank (full i hi).1 _ _
  have rank : finrank K (range f) = n.choose j := by
    have v : vInc L (by omega) A i j hj = finrank K (range f) := by
      unfold vInc Vij
      rw [ordinary_ker]
      rfl
    have dich := (advance full first sub hi out).1
    rw [v,Submodule.finrank_eq_zero] at dich
    exact dich.resolve_left fun zero => ne (show f ⟨q,hq⟩ ∈ (⊥ : Submodule K _) by
      rw [← zero]; exact mem_range_self _ _)
  have hs : Function.Surjective f := range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (rank.trans hd.symm))
  have sur : Function.Surjective (transfer s b i) := by
    intro u
    obtain ⟨y,hy⟩ := hs u
    exact ⟨read (L b) j hj y.val,
      (transfer_eq s (lower_kernel full first basis) b hi y.val y.property).trans hy⟩
  have he : finrank K (Qi (L b) j hj) = finrank K (Qi (L i) j hj) :=
    (full_rank (full b (basis.sub b.property)).1 j hj).trans hd.symm
  exact ⟨(injective_iff_surjective_of_finrank_eq_finrank (f := transfer s b i) he).mpr sur,sur⟩

/-- If every j-fold derivative of the quadratic output vanishes, then so
does that output. This tests actual homogeneous polynomials over K. -/
theorem detect (P : Parent K n) (h : j+2 ≤ n) (q : Op K n 2)
    (kill : ∀ a : Op K n j, act (mulOp a q).val (term P).val = 0) :
    act q.val (term P).val = 0 := by
  induction j with
  | zero =>
    have he := kill ⟨1,isHomogeneous_one _ _⟩
    rw [mulOp_val] at he
    simpa using he
  | succ j ih =>
    apply ih (by omega)
    intro a
    have hx (g : Cell n) : pderiv g (act (mulOp a q).val (term P).val) = 0 := by
      rw [← act_X,← act_mul,mulOp_val,← mul_assoc,mul_comm (X g)]
      exact kill (mulOp a (cellOp K g))
    have e := euler (diff (show j+2 ≤ n by omega) (mulOp a q) (term P))
    simp only [diff_val,hx,mul_zero,sum_const_zero] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

theorem edge_kernel (full : Full L n3 E) (basis : MaximalBlocks L B hj E)
    (both : TwoReadings L B E step) (s : Lifts L B hj) (b : B) {i : ι} (hi : i ∈ E)
    (sur : Function.Surjective (transfer s b i)) :
    ∀ q ∈ J_phys K n (by omega), act q.val (term (L b)).val = 0 ↔
      act q.val (term (L i)).val = 0 := by
  have hn : 2 ≤ n := by omega
  let W := fun k => IP K n 2 hn ⊓ Ann (term (L k)) 2 hn
  have hd (k) (hk : k ∈ E) : n.choose 2 + finrank K ↥(W k) = finrank K (IP K n 2 hn) := by
    have e := restrict_rank_add (read (L k) 2 hn) (IP K n 2 hn)
    rw [rk,range_domRestrict,full_read hn (full k hk),finrank_top,read_ker] at e
    rw [← full_rank (full k hk).1 2 hn]
    exact e
  have incl : W b ≤ W i := by
    intro q hq
    refine ⟨hq.1,(mem_Ann _ hn _).mpr (detect _ step q ?_)⟩
    intro x
    obtain ⟨u,hu⟩ := sur (read (L i) j hj x)
    let y := s.lift b u
    have h : mulOp y q ∈ IP K n (j+2) step ⊓ IF L B (j+2) step := by
      refine ⟨(mem_Ann _ step _).mpr ?_,(mem_IF _ _ _ _ _).mpr ?_⟩
      · rw [mulOp_val,act_mul,(mem_Ann _ hn q).mp hq.1,map_zero]
      · intro k hk
        by_cases he : k = b.val
        · rw [he,mulOp_val,act_mul,(mem_Ann _ hn q).mp hq.2,map_zero]
        have hy : act y.val (term (L k)).val = 0 :=
          (mem_IF _ _ _ _ _).mp (s.away b u) k (mem_erase.mpr ⟨he,hk⟩)
        rw [mulOp_val,mul_comm,act_mul,hy,map_zero]
    rw [both.kerHigher] at h
    have hv : x - y ∈ Ann (term (L i)) j hj := by
      rw [← read_ker,mem_ker,map_sub,sub_eq_zero]
      exact hu.symm
    have hh := (mem_Ann _ _ _).mp hv
    rw [Submodule.coe_sub,map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
    rw [mulOp_val,mul_comm,act_mul,hh,← act_mul,mul_comm]
    exact (mem_IF _ _ _ _ _).mp h.2 i hi
  have he := Submodule.eq_of_le_of_finrank_le incl
    (Nat.add_left_cancel ((hd i hi).trans (hd b (basis.sub b.property)).symm)).le
  intro q hq
  rw [← mem_Ann _ hn,← mem_Ann _ hn]
  exact ⟨fun h => (show q ∈ W i by rw [← he];exact ⟨hq,h⟩).2,
    fun h => (show q ∈ W b by rw [he];exact ⟨hq,h⟩).2⟩

end Paper1.Blocks
