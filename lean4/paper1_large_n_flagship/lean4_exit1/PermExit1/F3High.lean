module

public import PermExit1.F3Joint

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct
universe u v
variable {K : Type u} [Field K] {n p ℓ : ℕ} {ι : Type v}
    {L : ι → Parent K n} {n2 : 2 ≤ n}

/-- The ordered six classes are X, D, high, low, small, and narrow. -/
def batch (r : ι → Fin 6) (o : IndexOrder ι) (s : Finset (Fin 6)) : Finset ι := by
  classical
  exact (univ.filter fun t ↦ r (o.enum t) ∈ s).image o.enum

structure ActualPartition (a : EvalFamily L n2) (o : IndexOrder ι) (p : ℕ) (hp : p ≤ n) where
  role : ι → Fin 6
  ordered : Monotone (role ∘ o.enum)
  full : ∀ i, role i = 1 ↔ FullAt (L i) n2
  narrow : ∀ i, role i = 5 ↔ width (L i) (by omega) ≤ n/2
  medium : ∀ i, role i = 0 ↔ n/2 < width (L i) (by omega) ∧
    1000 * width (L i) (by omega) ≤ 562 * n
  window : Finset ℕ
  small : ∀ i, role i = 2 ∨ role i = 3 ∨ role i = 4 →
    (role i = 4 ↔ ∀ j ∈ window, ∀ hj : j ≤ n, n^12 * finrank K (Phi (L i) j hj) ≤ n.choose j)
  cutoff : ∀ t, role (o.enum t) = 2 ∨ role (o.enum t) = 3 →
    (role (o.enum t) = 2 ↔ n.choose p < 2 * finrank K (Vij a (by classical exact o.before t)
      (o.enum t) p hp))

variable (a : EvalFamily L n2)

def tuple (j : ℕ) (hj : j ≤ n) : a.columns j →ₗ[K] Tuple L (n-j) :=
  LinearMap.pi fun i ↦ ((diff hj).flip (term (L i))).comp (a.e i j)

abbrev Uspace (L : ι → Parent K n) (D : Finset ι) (j : ℕ) (hj : j ≤ n) :=
  ∀ i : D, ↥(Phi (L i) j hj)

def sumQuot (L : ι → Parent K n) (D : Finset ι) (j : ℕ) (hj : j ≤ n) :
    Uspace L D j hj →ₗ[K] readingSpace L D j hj :=
  LinearMap.pi fun i : D ↦ (inRad (L i) j hj).mkQ.comp (LinearMap.proj i)

def Lp (D : Finset ι) (j : ℕ) (hj : j ≤ n) := ker (readings a D j hj)

def highRead (D H : Finset ι) (j : ℕ) (hj : j ≤ n) :=
  (readings a H j hj).domRestrict (Lp a D j hj)

abbrev OnePack (a : EvalFamily L n2) (p : ℕ) :=
  ∀ j, (j = p ∨ j = p+1) → Op K n 1 →ₗ[K] a.columns j →ₗ[K] a.columns (j+1)

def degreeTwoAction (μ : OnePack a p) (Q : J_phys K n n2) :
    a.columns p →ₗ[K] a.columns (p+2) :=
  (2 : K)⁻¹ • ∑ g : Cell n,
    (μ (p+1) (.inr rfl) (cellOp K g)).comp (μ p (.inl rfl) (quadraticPartial g Q.val))

structure ElimAction (a : EvalFamily L n2) (p : ℕ) where
  μ₁ : OnePack a p
  μ₂ : J_phys K n n2 →ₗ[K] a.columns p →ₗ[K] a.columns (p+2)
  one : ∀ j h f x, (∀ i, a.e i (j+1) (μ₁ j h f x) = mulOp (a.e i j x) f) ∧
    a.π (j+1) (μ₁ j h f x) = mulOp (a.π j x) f
  two : ∀ Q x, (∀ i, a.e i (p+2) (μ₂ Q x) = mulOp (a.e i p x) Q.val) ∧
    a.π (p+2) (μ₂ Q x) = mulOp (a.π p x) Q.val

structure ActPack (a : EvalFamily L n2) (p : ℕ) extends ElimAction a p where
  commute : ∀ f g x, μ₁ (p+1) (.inr rfl) f (μ₁ p (.inl rfl) g x) =
    μ₁ (p+1) (.inr rfl) g (μ₁ p (.inl rfl) f x)
  compose : ∀ Q, μ₂ Q = degreeTwoAction a μ₁ Q

def quadPhi (P : Parent K n) (n2 : 2 ≤ n) (p : ℕ) (h : p+2 ≤ n) :
    J_phys K n n2 →ₗ[K] (Phi P p (by omega)) →ₗ[K] Phi P (p+2) h :=
  LinearMap.mk₂ K (fun Q u ↦ ⟨layerMul u.val (phi P 2 n2 Q.val),
    phi_mem_mul P p (by omega) h _ _ u.property (mem_range_self _ _)⟩)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)

def highAction (L : ι → Parent K n) (D : Finset ι) (n2 : 2 ≤ n) (p : ℕ) (h : p+2 ≤ n) :
    J_phys K n n2 →ₗ[K] Uspace L D p (by omega) →ₗ[K] Uspace L D (p+2) h :=
  LinearMap.mk₂ K (fun Q x i ↦ quadPhi (L i) n2 p h Q (x i))
    (by intros; funext; simp) (by intros; funext; simp)
    (by intros; funext; simp) (by intros; funext; simp)

end PermExit1.F3
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}
/-- The algebra only sees the three sets. The order is retained for the
prefix estimates and is never reconstructed from these sets. -/
structure Cuts (ι : Type v) where
  early : Finset ι
  high : Finset ι
  low : Finset ι

def ActualPartition.cuts {L : ι → Parent K n} {n2 : 2 ≤ n} {a : EvalFamily L n2}
    {o : IndexOrder ι} {p : ℕ} {h : p ≤ n} (s : ActualPartition a o p h) : Cuts ι :=
  ⟨batch s.role o {0,1}, batch s.role o {2}, batch s.role o {3}⟩

structure HighData (L : ι → Parent K n)
    (n2 : 2 ≤ n) (p ℓ : ℕ) (hp : p+2 = ℓ) (he : 1 ≤ ℓ ∧ ℓ < n)
    (a : EvalFamily L n2) : Type (max u v) where
  order : IndexOrder ι
  split : Cuts ι
  valid : ∀ j ∈ ({p,p+1,ℓ} : Finset ℕ), a.valid j ∧ Function.Surjective (a.π j)
  π : End K (Uspace L split.high p (by omega))
  Hlift : Uspace L split.high p (by omega) →ₗ[K]
    Lp a split.early p (by omega)
  idem : π.comp π = π
  proj : range π = (range (highRead a split.early
    split.high p (by omega))).comap (sumQuot L _ p (by omega))
  sec : (highRead a split.early split.high
    p (by omega)).comp Hlift = (sumQuot L _ p (by omega)).comp π
  actPack : ElimAction a p
  recov : ∀ j ∈ ({p,p+1} : Finset ℕ), ∀ hj : j ≤ n,
    ∃ R : Tuple L (n-j) →ₗ[K] Hom K n (n-j), ∀ x, R (tuple a j hj x) = targetRead a j hj x

variable {p ℓ : ℕ} {L : ι → Parent K n} {n2 : 2 ≤ n} {a : EvalFamily L n2} {hp : p+2 = ℓ} {he : 1 ≤ ℓ ∧ ℓ < n}
    (B : HighData L n2 p ℓ hp he a)

abbrev HighData.high := B.split.high
def HighData.low := B.split.low
abbrev HighData.early := B.split.early
abbrev HighData.U := Uspace L B.high p (by omega)
abbrev HighData.E := highRead a B.early B.high p (by omega)
abbrev HighData.ν := sumQuot L B.high p (by omega)

def HighData.loss :=
  (Submodule.map₂ (highAction L B.high n2 p (by omega)) ⊤ (ker B.π)).map
    (sumQuot L B.high (p+2) (by omega))

def HighData.err : Submodule K (Tuple L (n-(p+2))) :=
  ((Lp a B.early (p+2) (by omega) ⊓ ker (targetRead a (p+2) (by omega))) ⊓
    B.loss.comap (readings a B.high (p+2) (by omega))).map (tuple a (p+2) (by omega))

end PermExit1.F3
