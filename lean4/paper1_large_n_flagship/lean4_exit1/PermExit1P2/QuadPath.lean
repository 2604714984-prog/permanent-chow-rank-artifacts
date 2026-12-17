module

public import PermExit1P2.QuadInterior

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable [CharZero K] {s : ℕ} {I : P2BridgeInterface K n}

def pairs (C : Word n (s+2)) :=
  univ.filter fun p : Edge n × Word n s => Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = C.val

def SquareProduct (I : P2BridgeInterface K n) : Prop :=
  ∀ s (x : Layer K n 2) (y : Layer K n s) (C : Word n (s+2)),
    I.mul 2 s x y C = ∑ p ∈ pairs C, x p.1*y p.2

omit [CharZero K] in
theorem cleanZero {J : Space K n 2} {R : Flags n} {x : Layer K n 2} (h : x ∈ clean J R)
    (A : Edge n) {i : Fin n} (hi : i ∈ R) (ha : i ∈ A.val) : x A = 0 := by
  have m : A ∈ meets univ R := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,subset_univ _⟩,i,ha,hi⟩
  exact congrFun (LinearMap.mem_ker.mp h.2) ⟨A,m⟩

theorem productComm (law : SquareProduct I) {J : Space K n 2} {R : Flags n}
    {x : Layer K n 2} (h : x ∈ clean J R) {i} (hi : i ∈ R) (y : Layer K n s) :
    wordProject K (s+2) i (I.mul 2 s x y) = I.mul 2 s x (wordProject K s i y) := by
  funext C
  change (if i ∈ C.val then I.mul 2 s x y C else 0) = _
  rw [law,law]
  have zero : (0:K) = ∑ _p ∈ pairs C, (0:K) := by simp
  conv_lhs => arg 3; rw [zero]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro p hp
  have eq := (mem_filter.mp hp).2.2
  change (if i ∈ C.val then x p.1*y p.2 else 0) =
    x p.1*(if i ∈ p.2.val then y p.2 else 0)
  by_cases ha : i ∈ p.1.val
  · simp [cleanZero h _ hi ha]
  simp [← eq,ha,mul_ite]

omit [CharZero K] in
theorem pieceImage {k : ℕ} (Y : Space K n s) (Z : Space K n k) (i : Fin n) (b : Bool)
    (f : Layer K n s →ₗ[K] Layer K n k) (inc : ∀ y ∈ Y, f y ∈ Z)
    (comm : ∀ y, wordProject K k i (f y) = f (wordProject K s i y)) :
    ∀ y ∈ piece Y i b, f y ∈ piece Z i b := by
  cases b
  · intro y hy
    refine ⟨inc y hy.1,LinearMap.mem_ker.mpr ?_⟩
    rw [comm,LinearMap.mem_ker.mp hy.2,map_zero]
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨f y,inc y hy,comm y⟩

variable {n2 : 2 ≤ n} {A : LocalInput I L n2} {B : StrictMax A} {cfg : TreeConfig n}
  {tree : ReadTree A B cfg} {ξ : Flags n}

def outChild (w : Flow K n s) (v : Cursor K n s) (Z : Space K n (s+2)) (b : Bool) :=
  match w.act v with
  | .read i => piece Z i b
  | _ => Z

inductive joint (tree : ReadTree A B cfg) (ξ : Flags n) :
    ℕ → Cursor K n A.s → Space K n (A.s+2) → Prop where
  | root : joint tree ξ 0 tree.root (A.image B.Y.Y)
  | step {t v Z} (a : joint tree ξ t v Z) (b : Bool) :
    joint tree ξ (t+1) ((tree.flow ξ).child v b) (outChild (tree.flow ξ) v Z b)

theorem pairedLeaf {t v} (hv : (tree.flow ξ).reached t v) :
    ∃ Z, joint tree ξ t v Z := by
  induction t generalizing v with
  | zero => rw [Flow.reached] at hv;subst v; exact ⟨_,.root⟩
  | succ t ih =>
    obtain ⟨z,b,h,rfl⟩ := hv
    obtain ⟨_,h'⟩ := ih h
    exact ⟨_,.step h' b⟩

theorem joint.product (law : SquareProduct I) {t v Z} (h : joint tree ξ t v Z) :
    ∀ x ∈ clean A.J v.R, ∀ y ∈ v.pieces 0, I.mul 2 A.s x y ∈ Z := by
  induction h with
  | root =>
    intro x hx y hy
    change y ∈ tree.initial 0 at hy
    rw [tree.start] at hy
    exact apply_mem_map₂ _ hx.1 hy
  | @step t v Z h b ih =>
    unfold outChild Flow.act Flow.child Cursor.next
    split
    · next ha => simp only [ha];exact ih
    · next i ha => simp only [ha];exact ih
    · next i ha =>
      simp only [ha,Cursor.read]
      intro x hx
      have hx' : x ∈ clean A.J v.R := by
        refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
        funext D
        obtain ⟨j,hj,hv⟩ := (mem_filter.mp D.property).2
        exact cleanZero hx D.val (mem_insert_of_mem hv) hj
      exact pieceImage _ _ i b _ (ih x hx') (productComm law hx (mem_insert_self _ _))

