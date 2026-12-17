module

public import PermExit1.F3AbsorbIdentities
public import PermExit1.F3Nested

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n d : ℕ} (L : Parent K n)

def ordinaryRead (d : ℕ) : Op K n d →ₗ[K] (Sym (Fin n) d → K) where
  toFun p s := constantCoeff (act p.val
    (((s : Multiset (Fin n)).map fun i ↦ (linear K n (L i)).val).prod))
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [constantCoeff_smul]

def squareIndex (S : Sub (Fin n) d) := Sym.mk S.val.val S.property

theorem squareSelect (K : Type*) [Field K] (n d : ℕ) :
    Function.Surjective (Bridge.select K (squareIndex (n := n) (d := d))) := by
  have h : Function.Injective (squareIndex (n := n) (d := d)) :=
    fun _ _ e ↦ Subtype.ext (Finset.val_inj.mp (congrArg (fun t : Sym (Fin n) d ↦ t.val) e))
  intro x
  exact ⟨Function.extend squareIndex x 0,funext fun i ↦ h.extend_apply x _ i⟩

def absorbSource (n2 : 2 ≤ n) (d : ℕ) (hd : d ≤ n) :=
  (absorbers L n2 d).comap (phi L d hd)

def sourceRead (n2 : 2 ≤ n) (d : ℕ) (hd : d ≤ n) :=
  (ordinaryRead L d).domRestrict (absorbSource L n2 d hd)

theorem sourceLoss (n2 : 2 ≤ n) (hd : d ≤ n) :
    finrank K (range (sourceRead L n2 d hd)) + n.choose d ≤
      finrank K (absorbers L n2 d) + (n+d-1).choose d := by
  let T := Bridge.select K (squareIndex (n := n) (d := d))
  let U := range (sourceRead L n2 d hd)
  have le : U.map T ≤ absorbers L n2 d := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    exact p.property
  have h := restrict_rank_add T U
  rw [rk,range_domRestrict] at h
  have q := T.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (squareSelect K n d),finrank_top,layer_finrank,
    finrank_pi,Sym.card_sym_eq_choose,Fintype.card_fin] at q
  have t := Submodule.finrank_mono (show U ⊓ ker T ≤ ker T from inf_le_right)
  have k := Submodule.finrank_mono le
  change finrank K U + _ ≤ _
  rw [← h,← q,add_assoc,add_comm _ (n.choose d)]
  exact Nat.add_le_add k (Nat.add_le_add_left t _)

def productRead (v : Fin d → Cell n → K) : Dual K (Poly K n) where
  toFun f := constantCoeff (act f (∏ t, (linear K n (v t)).val))
  map_add' := by intros;simp
  map_smul' := by intros;simp [constantCoeff_smul]

def factorSpace := Submodule.span K (Set.range L)

theorem productTest (v : Fin d → Cell n → K) (hv : ∀ t, v t ∈ factorSpace L)
    (f : Op K n d) (hz : ordinaryRead L d f = 0) : productRead v f.val = 0 := by
  choose c hc using fun t ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hv t)
  have e (t : Fin d) :
      (linear K n (v t)).val = ∑ i, c t i • (linear K n (L i)).val := by
    rw [← hc t,map_sum]
    simp only [map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  change constantCoeff (act f.val (∏ t, (linear K n (v t)).val)) = 0
  simp only [e,Fintype.prod_sum,map_sum]
  apply sum_eq_zero
  intro g _
  let S := Sym.mk (univ.val.map g) (show (univ.val.map g).card = d by simp)
  have E := congrFun hz S
  change constantCoeff (act f.val ((univ.val.map g).map (fun i ↦ (linear K n (L i)).val)).prod) = 0 at E
  rw [Multiset.map_map] at E
  rw [Finset.prod_smul,map_smul,constantCoeff_smul]
  exact (congrArg ((∏ i, c i (g i)) • ·) E).trans (by simp)

def letters (a : Fin d → Cell n) : Idx n := ∑ i, Finsupp.single (a i) 1

def score (a : Fin d → Cell n) : ℤ := ∑ i, cellWeight (a i)

theorem sameScore {a b : Fin d → Cell n} (e : letters a = letters b) :
    score a = score b := by
  let F := Finsupp.liftAddHom (fun c : Cell n ↦ multiplesHom ℤ (cellWeight c))
  simpa [letters,score,F] using congrArg F e

theorem readCoeff (v : Fin d → Cell n → K) (a : Fin d → Cell n) :
    productRead v (∏ i, X (a i)) =
    ↑(∏ g, ((letters a) g).factorial) *
      (∑ b : Fin d → Cell n with letters b = letters a, ∏ t, v t (b t)) := by
  change constantCoeff (act (∏ i, X (a i)) (∏ t, (linear K n (v t)).val)) = _
  rw [show (∏ i, X (a i) : Poly K n) = monomial (letters a) 1 from
      (monomial_sum_one _ _).symm,act_diag]
  congr 1
  simp only [linear_apply,smul_eq_C_mul,C_mul_X_eq_monomial]
  rw [Fintype.prod_sum,coeff_sum,sum_filter]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← monomial_sum_prod,coeff_monomial]
  rfl

variable {L}

theorem leadEqual {a b : Fin d → Cell n} {v : Fin d → Cell n → K}
    (hv : ∀ i, precedes (v i) (a i)) (hs : score a ≤ score b)
    (h : (∏ i, v i (b i)) ≠ 0) : b = a := by
  have le : ∀ i ∈ univ, cellWeight (b i) ≤ cellWeight (a i) :=
    fun i hi ↦ (hv i).2 _ (prod_ne_zero_iff.mp h i hi)
  exact funext fun i ↦ cellWeight_inj
    ((sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) hs) i (mem_univ _))

theorem rejectWord {a b : Fin d → Cell n} {v : Fin d → Cell n → K}
    (hv : ∀ i, precedes (v i) (a i)) (hs : score a ≤ score b)
    (ne : letters a ≠ letters b) :
    productRead v (∏ i, X (b i)) = 0 := by
  rw [readCoeff]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro c hc
  have hl := (mem_filter.mp hc).2
  by_contra hz
  exact ne ((leadEqual hv (hs.trans_eq (sameScore hl).symm) hz) ▸ hl)

theorem acceptWord [CharZero K] {a : Fin d → Cell n} {v : Fin d → Cell n → K}
    (hv : ∀ i, precedes (v i) (a i)) : productRead v (∏ i, X (a i)) ≠ 0 := by
  rw [readCoeff,sum_eq_single_of_mem a (by simp)]
  · exact mul_ne_zero (by exact_mod_cast (prod_ne_zero_iff.mpr
      (fun g _ ↦ Nat.factorial_ne_zero ((letters a) g))))
      (prod_ne_zero_iff.mpr (fun i _ ↦ (hv i).1))
  · intro b hb ne
    by_contra hz
    exact ne (leadEqual hv (sameScore (mem_filter.mp hb).2).symm.le hz)

theorem lettersHit {a b : Fin d → Cell n} (h : letters a = letters b)
    (i : Fin d) : ∃ j, a i = b j := by
  by_contra! bad
  have ne : letters a (a i) ≠ 0 := by
    have hh : 1 ≤ letters a (a i) := by
      simp only [letters,Finsupp.finsetSum_apply]
      exact le_trans (show 1 ≤ (Finsupp.single (a i) (1:ℕ)) (a i) from by simp)
        (single_le_sum (f := fun t ↦ Finsupp.single (a t) (1:ℕ) (a i))
          (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    omega
  rw [h] at ne
  exact ne (by simp [letters,Finsupp.finsetSum_apply,fun j ↦ (bad j).symm])

end PermExit1.F3
