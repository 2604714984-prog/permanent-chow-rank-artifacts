module

public import PermExit1P2.FinalQuad
public import PermExit1P2.CommonPrefix

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

def key (ξ : Fin n → ℝ) (A : Flags n) : ℝ ×ₗ Lex (Fin n → ℤ) :=
  toLex (∑ i ∈ A, ξ i, toLex fun i => if i ∈ A then 1 else 0)

theorem keyInj (ξ : Fin n → ℝ) : Function.Injective (key ξ) := by
  intro A B h
  have e := congrArg (fun x => ofLex (ofLex x).2) h
  ext i
  have z : (if i ∈ A then (1:ℤ) else 0) = if i ∈ B then 1 else 0 := congrFun e i
  split_ifs at z <;> simp_all

theorem keyUnion {A B : Flags n} (ξ : Fin n → ℝ) (h : Disjoint A B) :
    key ξ (A ∪ B) = key ξ A + key ξ B := by
  apply ofLex.injective
  apply Prod.ext
  · exact sum_union h
  apply ofLex.injective
  funext i
  change (if i ∈ A ∪ B then (1:ℤ) else 0) = (if i ∈ A then 1 else 0) + if i ∈ B then 1 else 0
  simp only [mem_union]
  split_ifs <;> grind [disjoint_left]

theorem keyStrict {x y : ℝ ×ₗ Lex (Fin n → ℤ)} (h : x < y) (z : ℝ ×ₗ Lex (Fin n → ℤ)) :
    x+z < y+z := by
  rcases Prod.Lex.lt_iff.mp h with a|⟨a,b⟩
  · exact Prod.Lex.lt_iff.mpr (.inl (add_lt_add_left a _))
  apply Prod.Lex.lt_iff.mpr
  refine Or.inr ⟨congrArg (· + (ofLex z).1) a,?_⟩
  obtain ⟨i,hi,lt⟩ := b
  exact ⟨i,fun j hj => congrArg (· + ofLex (ofLex z).2 j) (hi j hj),add_lt_add_left lt _⟩

def col (V : Space K n d) (A : Word n d) : Module.Dual K V :=
  (LinearMap.proj A).comp V.subtype

def rank (V : Space K n d) (S : Finset (Word n d)) :=
  dim (span K (col V '' (↑S : Set (Word n d))))

def inside (d : ℕ) (U : Flags n) := univ.filter fun A : Word n d => A.val ⊆ U

def wt (ξ : Fin n → ℝ) (A : Word n d) := ∑ i ∈ A.val, ξ i

def first (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ) (A : Word n d) :=
  A.val ⊆ U ∧ ∃ x ∈ V, x A ≠ 0 ∧ ∀ B : Word n d, B.val ⊆ U → x B ≠ 0 →
    key ξ B.val ≤ key ξ A.val

def heads (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ) (t : ℝ) :=
  univ.filter fun A => first V U ξ A ∧ t ≤ wt ξ A

theorem headRank (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ) (t : ℝ)
    (S : Finset (Word n d)) (h : ∀ A ∈ S, A.val ⊆ U ∧ t ≤ wt ξ A) :
    rank V S ≤ (heads V U ξ t).card := by
  let T := heads V U ξ t
  let W := span K (col V '' (↑T : Set (Word n d)))
  have g : span K (col V '' (↑S : Set (Word n d))) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨A,ha,rfl⟩
    change col V A ∈ W
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W),mem_dualAnnihilator]
    intro x hx
    change x.val A = 0
    by_contra hz
    let P := (inside d U).filter fun B => x.val B ≠ 0
    have a : A ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h A ha).1⟩,hz⟩
    obtain ⟨B,hb,q⟩ := exists_max_image P (fun B => key ξ B.val) ⟨A,a⟩
    obtain ⟨l,k⟩ := mem_filter.mp hb
    have m : B ∈ T := mem_filter.mpr ⟨mem_univ _,⟨(mem_filter.mp l).2,x.val,x.property,k,
      fun C hc hy => q C (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,hy⟩)⟩,
      (h A ha).2.trans (Prod.Lex.monotone_fst _ _ (q A a))⟩
    exact k ((mem_dualCoannihilator x).mp hx (col V B) (subset_span ⟨B,m,rfl⟩))
  refine (dim_mono g).trans ?_
  unfold W dim
  rw [Set.image_eq_range]
  exact_mod_cast (finrank_range_le_card (R:=K) (fun A : T => col V A)).trans_eq (Fintype.card_coe _)

theorem headIndep (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ)
    (T : Finset (Word n d)) (h : ∀ A ∈ T, first V U ξ A) : LinearIndepOn K (col V) T := by
  induction T using Finset.strongInductionOn
  case _ T ih =>
    rcases eq_empty_or_nonempty T with rfl|hne
    · simp
    obtain ⟨A,ha,q⟩ := exists_min_image T (fun A => key ξ A.val) hne
    have a := ih _ (erase_ssubset ha) (fun B hb => h B (mem_of_mem_erase hb))
    obtain ⟨_,x,hx,nz,l⟩ := h A ha
    let y : V := ⟨x,hx⟩
    have e : span K (col V '' (↑(T.erase A) : Set (Word n d))) ≤
        LinearMap.ker (Module.Dual.eval K V y) := by
      apply span_le.mpr
      rintro _ ⟨B,hb,rfl⟩
      obtain ⟨ne,m⟩ := mem_erase.mp hb
      apply LinearMap.mem_ker.mpr
      change x B = 0
      by_contra k
      exact ne (Subtype.ext (keyInj ξ (le_antisymm (l B (h B m).1 k) (q B m))))
    have p := a.insert (show col V A ∉ span K (col V '' (↑(T.erase A) : Set (Word n d)))
      from fun g => nz (LinearMap.mem_ker.mp (e g)))
    rwa [← coe_insert,insert_erase ha] at p
