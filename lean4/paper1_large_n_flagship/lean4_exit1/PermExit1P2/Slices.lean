module

public import PermExit1P2.Room

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n}

variable {s : ℕ}

def site (x : Layer K n 1) (i : Fin n) := x ⟨{i},by simp⟩

def Supported (R P : Finset (Fin n)) (Y : Space K n s) :=
  ∀ y ∈ Y, ∀ S : Word n s, y S ≠ 0 → S.val ∩ R = P

def Avoids (x : Layer K n 1) (R : Finset (Fin n)) := ∀ i ∈ R, site x i = 0

def Multiplies (A : LocalInput I L n2) (R : Finset (Fin n))
    {j : ℕ} (Y : Space K n j) (Z : Space K n (j+1)) :=
  ∀ x ∈ A.X, Avoids x R → ∀ y ∈ Y, I.mul 1 j x y ∈ Z

/-- F1 的逐词乘法和 F3 的收缩、邻乘，保留纯片的原标号。 -/
structure P2SliceInterface (A : LocalInput I L n2) : Prop where
  comm : ∀ (j : ℕ) (i : Fin n) x, site x i = 0 → ∀ y,
    wordProject K (j+1) i (I.mul 1 j x y) = I.mul 1 j x (wordProject K j i y)
  strip : ∀ (j : ℕ) (i : Fin n) x, site x i ≠ 0 → ∀ y,
    wordProject K j i y = 0 → wordProject K (j+1) i (I.mul 1 j x y) = 0 → y = 0
  contract : ∀ R : Finset (Fin n), ∀ i ∉ R, L i ∉ slotSpan L R →
    ∃ x ∈ A.X, Avoids x R ∧ site x i ≠ 0
  neighbor : ∀ R P : Finset (Fin n), P ⊆ R → ∀ j u : ℕ, P.card+u = j → u < n-R.card →
    ∀ (Y : Space K n j) (Z : Space K n (j+1)), Supported R P Y → Multiplies A R Y Z →
    let m := n-R.card
    let q := adjacentSize m u
    dim Y/m.choose u ≤ dim Z/m.choose (u+1) + defectMean L R q/q

omit [CharZero K] in
theorem supportPiece {R P : Finset (Fin n)} {Y : Space K n s} (h : Supported R P Y)
    (i : Fin n) (a : Bool) :
    Supported (insert i R) (if a then insert i P else P) (piece Y i a) := by
  intro y hy S he
  cases a
  · have g : y ∈ Y ∧ wordProject K s i y = 0 := hy
    have hn : i ∉ S.val := by
      intro hh
      have e := congrFun g.2 S
      simp [wordProject,hh,he] at e
    simp only [Bool.false_eq_true,ite_false,← h y g.1 S he]
    ext j
    by_cases hj : j = i
    · simp [hj,hn]
    · simp [hj]
  · obtain ⟨z,hz,rfl⟩ := mem_map.mp (show y ∈ Y.map (wordProject K s i) from hy)
    have hi : i ∈ S.val := by
      by_contra hi
      simp [wordProject,hi] at he
    have g := h z hz S (by simpa [wordProject,hi] using he)
    rw [ite_eq_left rfl,← g]
    ext j
    by_cases hj : j = i
    · simp [hj,hi]
    · simp [hj]

variable {A : LocalInput I L n2}

theorem multiplyPiece (laws : P2SliceInterface A) {R : Finset (Fin n)} {Y : Space K n s}
    {Z : Space K n (s+1)} (g : Multiplies A R Y Z) (i : Fin n) (a : Bool) :
    Multiplies A (insert i R) (piece Y i a) (piece Z i a) := by
  intro x hx he y hy
  have hn := he i (mem_insert_self _ _)
  have hu : Avoids x R := fun j hj => he j (mem_insert_of_mem hj)
  cases a
  · have h : y ∈ Y ∧ wordProject K s i y = 0 := hy
    refine ⟨g x hx hu y h.1,LinearMap.mem_ker.mpr ?_⟩
    rw [laws.comm _ _ _ hn, h.2, map_zero]
  · obtain ⟨z,hz,rfl⟩ := mem_map.mp (show y ∈ Y.map (wordProject K s i) from hy)
    exact mem_map.mpr ⟨_,g x hx hu z hz,laws.comm _ _ _ hn z⟩

theorem crossRank (laws : P2SliceInterface A) {R : Finset (Fin n)} {Y : Space K n s}
    {Z : Space K n (s+1)} (g : Multiplies A R Y Z) (i : Fin n) (hi : i ∉ R)
    (nz : L i ∉ slotSpan L R) : dim (piece Y i false) ≤ dim (piece Z i true) := by
  obtain ⟨x,hx,ha,hb⟩ := laws.contract R i hi nz
  let f := (wordProject K (s+1) i).comp (I.mul 1 s x)
  have h : (piece Y i false).map f ≤ piece Z i true := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨_,g x hx ha y hy.1,rfl⟩
  have he : piece Y i false ⊓ LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    exact laws.strip s i x hb y hy.1.2 hy.2
  have w := rankOfMap f (piece Y i false)
  rw [he,show dim (⊥ : Space K n s) = 0 by simp [dim], add_zero] at w
  exact w.symm.trans_le (dim_mono h)

def CommonSlices (A : LocalInput I L n2) (v : Cursor K n A.s) :=
  ∀ j, Supported v.R v.hits (v.pieces j) ∧ Multiplies A v.R (v.pieces j) (v.pieces (j+1))

variable {B : StrictMax A} {cfg : TreeConfig n}

theorem ReadTree.common (tree : ReadTree A B cfg) (laws : P2SliceInterface A) (ξ : Flags n)
    {t : ℕ} {v} (hv : (tree.flow ξ).reached t v) : CommonSlices A v := by
  induction t generalizing v with
  | zero =>
    rw [Flow.reached] at hv
    subst v
    intro j
    constructor
    · intro y _ S _
      simp [flow,root]
    · intro x hx _ y hy
      change y ∈ tree.initial j at hy
      change _ ∈ tree.initial (j+1)
      rw [tree.start] at hy ⊢
      rw [powerPiece]
      exact apply_mem_map₂ _ hx hy
  | succ t ih =>
    obtain ⟨z,a,hz,rfl⟩ := hv
    intro j
    unfold Flow.child Cursor.next
    split
    · exact ih hz j
    · exact ih hz j
    · next i _ => exact ⟨supportPiece (ih hz j).1 i a, multiplyPiece laws (ih hz j).2 i a⟩

theorem CommonSlices.adjacent {v : Cursor K n A.s} (h : CommonSlices A v)
    (laws : P2SliceInterface A) (hh : v.hits.card ≤ A.s) (j : ℕ) (hu : v.occupation+j < v.m) :
    let q := adjacentSize v.m (v.occupation+j)
    v.level j ≤ v.level (j+1) + defectMean L v.R q/q := by
  have e := laws.neighbor v.R v.hits v.subset (A.s+j) (v.occupation+j)
    (by unfold Cursor.occupation;omega) hu _ _ (h j).1 (h j).2
  exact e

theorem CommonSlices.cross {v : Cursor K n A.s} (h : CommonSlices A v)
    (laws : P2SliceInterface A) (i : Fin n) (hi : i ∉ v.R) (nz : L i ∉ slotSpan L v.R)
    (j : ℕ) : v.absent i j ≤ v.present i (j+1) := by
  unfold Cursor.absent Cursor.present
  rw [show v.occupation+(j+1)-1=v.occupation+j by omega]
  exact div_le_div_of_nonneg_right (crossRank laws (h j).2 i hi nz) (by positivity)
