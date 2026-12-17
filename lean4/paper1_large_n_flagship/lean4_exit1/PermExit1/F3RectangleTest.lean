module

public import PermExit1.F3Leading

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

def quadValue (p : Op K n 2) (u v : Cell n → K) :=
  constantCoeff (act p.val ((linear K n u).val * (linear K n v).val))

def quadTest (n2 : 2 ≤ n) (u v : Cell n → K) : Dual K (J_phys K n n2) where
  toFun p := quadValue p.val u v
  map_add' := by intros; simp [quadValue]
  map_smul' := by intros; simp [quadValue,constantCoeff_smul]

theorem cellValue (u v : Cell n → K) (a b : Cell n) :
    quadValue (cellPair K a b) u v = u a * v b + u b * v a := by
  change constantCoeff (act (X a * X b) _) = _
  rw [act_mul,act_X,act_X,pderiv_mul,pderiv_linear,pderiv_linear]
  simp [pderiv_linear]
  ring

def companion (a b : Cell n) : Cell n := (a.1,b.2)

def testQuad (K : Type*) [Field K] [CharZero K] (n2 : 2 ≤ n)
    (a b : Cell n) : J_phys K n n2 :=
  if h : a.1 = b.1 ∨ a.2 = b.2 then axisQuad K n2 a b h
  else rectQuad K n2 false a.1 b.1 a.2 b.2

theorem rectangleValue [CharZero K] (n2 : 2 ≤ n) (u v : Cell n → K) (a b : Cell n) :
    quadTest n2 u v (testQuad K n2 a b) =
    u a * v b + u b * v a -
    (if a.1 = b.1 ∨ a.2 = b.2 then 0 else
      u (companion a b) * v (companion b a) + u (companion b a) * v (companion a b)) := by
  rw [testQuad]
  split
  · rw [sub_zero];exact cellValue u v a b
  · change quadValue (cellPair K a b - cellPair K (companion a b) (companion b a)) u v = _
    have e (x y : Op K n 2) : quadValue (x-y) u v = quadValue x u v - quadValue y u v := by
      simp [quadValue]
    rw [e,cellValue,cellValue]

def precedes (u : Cell n → K) (a : Cell n) :=
  u a ≠ 0 ∧ ∀ i, u i ≠ 0 → cellWeight i ≤ cellWeight a

def pairWeight (x : Pair n) := cellWeight x.1 + cellWeight x.2

theorem exchangeWeight (a b : Cell n) :
    cellWeight (companion a b) + cellWeight (companion b a) = cellWeight a + cellWeight b := by
  unfold cellWeight companion
  dsimp
  ring

theorem pairDetect {u v : Cell n → K} {x : Pair n} (hu : precedes u x.1)
    (hv : precedes v x.2) (a b : Cell n) (h : pairWeight x ≤ cellWeight a + cellWeight b)
    (hn : u a * v b ≠ 0) : x.1 = a ∧ x.2 = b := by
  have h₁ := hu.2 a (left_ne_zero_of_mul hn)
  have h₂ := hv.2 b (right_ne_zero_of_mul hn)
  unfold pairWeight at h
  exact ⟨cellWeight_inj (by omega),cellWeight_inj (by omega)⟩

theorem crossFlip (x y : Pair n) (h : ¬(y.1.1 = y.2.1 ∨ y.1.2 = y.2.2))
    (he : (x.1 = companion y.1 y.2 ∧ x.2 = companion y.2 y.1) ∨
      (x.1 = companion y.2 y.1 ∧ x.2 = companion y.1 y.2)) :
    ¬ (ascending x ↔ ascending y) := by
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp only [ascending,ha,hb,companion] <;> omega

theorem offDiagonal [CharZero K] (n2 : 2 ≤ n) {u v : Cell n → K} {x y : Pair n}
    (hu : precedes u x.1) (hv : precedes v x.2)
    (hw : pairWeight x ≤ pairWeight y) (hc : ascending x ↔ ascending y) :
    quadTest n2 u v (testQuad K n2 y.1 y.2) = u y.1 * v y.2 + u y.2 * v y.1 := by
  rw [rectangleValue]
  suffices e : (if y.1.1 = y.2.1 ∨ y.1.2 = y.2.2 then (0:K) else
      u (companion y.1 y.2) * v (companion y.2 y.1) +
      u (companion y.2 y.1) * v (companion y.1 y.2)) = 0 by rw [e,sub_zero]
  split
  · rfl
  · rename_i hn
    have h := hw.trans_eq (exchangeWeight y.1 y.2).symm
    have e₁ : u (companion y.1 y.2) * v (companion y.2 y.1) = 0 := by
      by_contra he
      exact crossFlip x y hn (.inl (pairDetect hu hv _ _ h he)) hc
    rw [e₁,zero_add]
    by_contra he
    exact crossFlip x y hn (.inr (pairDetect hu hv _ _ (h.trans_eq (add_comm _ _)) he)) hc


theorem mainDiagonal [CharZero K] (n2 : 2 ≤ n) {u v : Cell n → K} {x : Pair n}
    (hu : precedes u x.1) (hv : precedes v x.2) :
    quadTest n2 u v (testQuad K n2 x.1 x.2) ≠ 0 := by
  rw [offDiagonal n2 hu hv le_rfl Iff.rfl]
  by_cases he : x.1 = x.2
  · rw [he,← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (he ▸ hu.1) hv.1)
  · have h : u x.2 * v x.1 = 0 := by
      by_contra hh
      exact he (pairDetect hu hv _ _ (le_of_eq (add_comm _ _)) hh).1
    rw [h,add_zero]
    exact mul_ne_zero hu.1 hv.1

variable (L : Parent K n) (n2 : 2 ≤ n) (S T : Finset (Fin n))

def slotSpan (S : Finset (Fin n)) : Forms K n := colSpan K L S

def edges (S T : Finset (Fin n)) :=
  univ.filter fun t : Sub (Fin n) 2 ↦ t.val ⊆ T ∧ ¬ Disjoint t.val S

def edgeRead : J_phys K n n2 →ₗ[K] (↥(edges S T) → K) :=
  (Bridge.select K (Subtype.val : ↥(edges S T) → _)).comp ((phi L 2 n2).domRestrict _)

def squareRead : J_phys K n n2 →ₗ[K] (↥S → K) :=
  LinearMap.pi fun i : S ↦ quadTest n2 (L i) (L i)

def fullRead := (edgeRead L n2 S T).prod (squareRead L n2 S)

theorem slotPairZero (hs : S ⊆ T) (Q : J_phys K n n2) (h : fullRead L n2 S T Q = 0)
    (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ T) : quadTest n2 (L i) (L j) Q = 0 := by
  by_cases he : i = j
  · subst j
    exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
  let a : Sub (Fin n) 2 := ⟨{i,j},by simp [he]⟩
  have ha : a ∈ edges S T := mem_filter.mpr ⟨mem_univ _,
    insert_subset (hs hi) (singleton_subset_iff.mpr hj),
    fun hd ↦ disjoint_left.mp hd (mem_insert_self _ _) hi⟩
  have heq : phi L 2 n2 Q.val a = 0 := congrFun (congrArg Prod.fst h) ⟨a,ha⟩
  rw [phi_eval] at heq
  simp only [a,prod_insert (show i ∉ ({j} : Finset _) by simp [he]),prod_singleton] at heq
  exact heq

theorem spanPairZero (hs : S ⊆ T) (Q : J_phys K n n2) (h : fullRead L n2 S T Q = 0)
    (u : Cell n → K) (hu : u ∈ slotSpan L S) (v : Cell n → K) (hv : v ∈ slotSpan L T) :
    quadTest n2 u v Q = 0 := by
  change quadValue Q.val u v = 0
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,hi,rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,hj,rfl⟩ := hv
      exact slotPairZero L n2 S T hs Q h i hi j hj
    | zero => simp [quadValue]
    | add _ _ _ _ h₁ h₂ => simp [quadValue,mul_add] at h₁ h₂ ⊢;rw [h₁,h₂,add_zero]
    | smul c _ _ he => simp [quadValue,constantCoeff_smul] at he ⊢;simp [he]
  | zero => simp [quadValue]
  | add _ _ _ _ h₁ h₂ => simp [quadValue,add_mul] at h₁ h₂ ⊢;rw [h₁,h₂,add_zero]
  | smul c _ _ he => simp [quadValue,constantCoeff_smul] at he ⊢;simp [he]

end PermExit1.F3
