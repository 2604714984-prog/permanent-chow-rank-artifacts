module
public import PermPaper4Barriers.BandGeneric
public import PermPaper4Barriers.GradModel
open Finset MvPolynomial Matrix
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section

/-! Free symmetric endpoints of a polarized band.

The label `u` picks one auxiliary basis vector. The row `(u,t)` is the
full coordinate vector of the product over `t`, supported in summand `u`.
Using this matrix on the input and its transpose on the output realizes the
evaluation and insertion operations for any chosen bases of symmetric powers.
Rows of degree zero use the empty product. Degrees above `n` have no rows. -/

abbrev Face {U : Type} (n : ℕ) (k : U → ℕ) :=
  Σ u : U, {t : Finset (Fin n) // t.card = k u}

variable {K I U : Type} [Field K] [Fintype I] {n m : ℕ} {A : U → Type}

/-- The product of the selected slots, as an element of the actual homogeneous component. -/
def faceProduct (s : {t : Finset (Fin n) // t.card = m}) (w : Fin n × I → K) :
    Grad.Forms I K m :=
  ⟨∏ j ∈ s.val, Grad.linear (fun i => w (j,i)), by
    rw [mem_homogeneousSubmodule]
    simpa [s.property] using IsHomogeneous.prod s.val
      (fun j => Grad.linear (fun i => w (j,i))) (fun _ => 1) (fun j _ => Grad.linear_degree _)⟩

/-- Coordinate `a` in the block embedding with label `u`. -/
def faceEntry (k : U → ℕ) (e : ∀ u : U, Grad.Forms I K (k u) ≃ₗ[K] (A u → K))
    (u : U) (a : Σ v, A v) : Module.Dual K (Grad.Forms I K (k u)) := by
  classical
  exact if h : a.1 = u then
    (LinearMap.proj (h ▸ a.2 : A u)).comp (e u).toLinearMap else 0

variable [CharZero K]

/-- A polynomial presentation valid simultaneously on all frames, with no
degree increase under an arbitrary linear functional on the symmetric power. -/
theorem face_parametric (s : {t : Finset (Fin n) // t.card = m})
    (l : Module.Dual K (Grad.Forms I K m)) :
    ∃ p : MvPolynomial (Fin n × I) K, p.IsHomogeneous m ∧
      ∀ w, eval w p = l (faceProduct s w) := by
  induction Grad.point_span l using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨x,rfl⟩ := hl
    refine ⟨∏ j ∈ s.val, ∑ i, C (x i) * X (j,i), ?_, fun w => ?_⟩
    · simpa [s.property] using IsHomogeneous.prod s.val
        (fun j => ∑ i, C (x i) * X (j,i)) (fun _ => 1)
        (fun _ _ => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _)
    · change _ = eval x (∏ j ∈ s.val, Grad.linear (fun i => w (j,i)))
      simp [Grad.linear_eval,dotProduct]
  | zero => exact ⟨0,isHomogeneous_zero ..,by simp⟩
  | add l r _ _ hl hr =>
    obtain ⟨p,hp,ep⟩ := hl
    obtain ⟨q,hq,eq⟩ := hr
    exact ⟨p + q,hp.add hq,by simp [ep,eq]⟩
  | smul c l _ hl =>
    obtain ⟨p,hp,ep⟩ := hl
    exact ⟨C c * p,hp.C_mul c,by simp [ep]⟩

/-- The slot-product matrix over independent frame coordinates. -/
def endpoint (n : ℕ) (k : U → ℕ) (e : ∀ u : U, Grad.Forms I K (k u) ≃ₗ[K] (A u → K)) :
    Matrix (Face n k) (Σ u, A u) (MvPolynomial (Fin n × I) K) :=
  Matrix.of fun i a => (face_parametric i.2 (faceEntry k e i.1 a)).choose

variable (k : U → ℕ) (e : ∀ u : U, Grad.Forms I K (k u) ≃ₗ[K] (A u → K))

theorem endpoint_homogeneous (i : Face n k) (a : Σ u, A u) :
    (endpoint n k e i a).IsHomogeneous (k i.1) :=
  (face_parametric i.2 (faceEntry k e i.1 a)).choose_spec.1

theorem endpoint_degree (i : Face n k) (a : Σ u, A u) :
    (endpoint n k e i a).totalDegree ≤ k i.1 :=
  (endpoint_homogeneous k e i a).totalDegree_le

theorem endpoint_eval (w : Fin n × I → K) (i : Face n k) (a : Σ u, A u) :
    atFrame (endpoint n k e) w i a = faceEntry k e i.1 a (faceProduct i.2 w) :=
  (face_parametric i.2 (faceEntry k e i.1 a)).choose_spec.2 w

theorem endpoint_same (w : Fin n × I → K) (u : U)
    (s : {t : Finset (Fin n) // t.card = k u}) (a : A u) :
    atFrame (endpoint n k e) w ⟨u,s⟩ ⟨u,a⟩ = e u (faceProduct s w) a := by
  rw [endpoint_eval]
  simp [faceEntry]

theorem endpoint_other (w : Fin n × I → K) {u v : U} (h : v ≠ u)
    (s : {t : Finset (Fin n) // t.card = k u}) (a : A v) :
    atFrame (endpoint n k e) w ⟨u,s⟩ ⟨v,a⟩ = 0 := by
  rw [endpoint_eval]
  simp [faceEntry,h]

/-- Coordinate frame witnessing simultaneous independence in every auxiliary slot. -/
def coordinateFrame (K : Type) [Field K] (q : Fin n ↪ I) : Fin n × I → K := by
  classical
  exact fun ji => if ji.2 = q ji.1 then 1 else 0

def facePoint (K : Type) [Field K] (q : Fin n ↪ I) (t : Finset (Fin n)) : I → K := by
  classical
  exact fun i => if i ∈ t.map q then 1 else 0

omit [CharZero K] in
theorem coordinate_linear (q : Fin n ↪ I) (j : Fin n) :
    Grad.linear (fun i => coordinateFrame K q (j,i)) = X (q j) := by
  classical
  simp [Grad.linear,coordinateFrame,ite_mul]

omit [CharZero K] in
theorem coordinate_product (q : Fin n ↪ I) (s : {t : Finset (Fin n) // t.card = m}) :
    (faceProduct s (coordinateFrame K q)).val =
      ∏ j ∈ s.val, (X (q j) : MvPolynomial I K) := by
  exact prod_congr rfl (fun j _ => coordinate_linear q j)

omit [CharZero K] in
theorem indicator_product (q : Fin n ↪ I)
    (s t : {t : Finset (Fin n) // t.card = m}) :
    Grad.point (facePoint K q s.val) (faceProduct t (coordinateFrame K q)) =
      if s = t then 1 else 0 := by
  classical
  change eval (facePoint K q s.val) (faceProduct t (coordinateFrame K q)).val = _
  rw [coordinate_product, map_prod]
  split_ifs with h
  · subst t
    exact prod_eq_one fun j hj => by simp [facePoint, hj]
  · have ht : ¬ t.val ⊆ s.val := by
      intro hsub
      exact h (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [s.property,t.property])).symm)
    obtain ⟨j,hj,hs⟩ := not_subset.mp ht
    exact prod_eq_zero hj (by simp [facePoint,hs])

/-- The coordinate projection to one auxiliary block. -/
def pickBlock (K : Type) [Field K] (A : U → Type) (u : U) :
    ((Σ v, A v) → K) →ₗ[K] (A u → K) :=
  LinearMap.pi fun a => LinearMap.proj ⟨u,a⟩

def faceDual (q : Fin n ↪ I) (i : Face n k) : Module.Dual K ((Σ u, A u) → K) :=
  (Grad.point (facePoint K q i.2.val)).comp
    ((e i.1).symm.toLinearMap.comp (pickBlock K A i.1))

theorem pick_same (w : Fin n × I → K) (u : U)
    (s : {t : Finset (Fin n) // t.card = k u}) :
    pickBlock K A u ((atFrame (endpoint n k e) w).row ⟨u,s⟩) = e u (faceProduct s w) := by
  funext a
  exact endpoint_same k e w u s a

theorem pick_other (w : Fin n × I → K) {u v : U} (h : v ≠ u)
    (s : {t : Finset (Fin n) // t.card = k u}) :
    pickBlock K A v ((atFrame (endpoint n k e) w).row ⟨u,s⟩) = 0 := by
  funext a
  exact endpoint_other k e w h s a

theorem endpoint_independent (q : Fin n ↪ I) :
    LinearIndependent K (atFrame (endpoint n k e) (coordinateFrame K q)).row := by
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _ (faceDual k e q) ?_ ?_
  · rintro ⟨u,s⟩ ⟨v,t⟩ h
    by_cases huv : u = v
    · subst v
      have hst : s ≠ t := fun he => h (congrArg (Sigma.mk u) he)
      simp [faceDual,pick_same,indicator_product,hst]
    · simp [faceDual,pick_other k e _ huv]
  · rintro ⟨u,s⟩
    simp [faceDual,pick_same,indicator_product]

variable [Fintype U] [∀ u, Fintype (A u)]

theorem endpoint_full (q : Fin n ↪ I) :
    ∃ w, (atFrame (endpoint n k e) w).rank = Fintype.card (Face n k) :=
  ⟨coordinateFrame K q,(endpoint_independent k e q).rank_matrix⟩

end
end PermPaper4Barriers.Band

