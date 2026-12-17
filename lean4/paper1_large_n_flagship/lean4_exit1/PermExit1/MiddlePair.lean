module

public import PermExit1.Readings

/-! The weighted top form on exactly the two simultaneous reading images. -/
@[expose] public section
noncomputable section
namespace PermExit1
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K]

theorem rank_transfer {U V W Z : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (A : U →ₗ[K] V) (f : V →ₗ[K] Z) (C : U →ₗ[K] W) (hs : Function.Surjective A)
    (h : ∀ a, f (A a) = 0 ↔ C a = 0) : rk f = rk C := by
  have e : ker (f.comp A) = ker C := by
    ext a
    exact h a
  have ht := (f.comp A).finrank_range_add_finrank_ker
  rw [e, range_comp_of_range_eq_top _ (range_eq_top.mpr hs)] at ht
  exact Nat.add_right_cancel (ht.trans C.finrank_range_add_finrank_ker.symm)

variable {n : ℕ} (P : Parent K n) (j : ℕ) (hj : j ≤ n)

def qiPair := Classical.choose (pair_true P j hj)

theorem qiPair_read (a : Op K n j) (b : Op K n (n-j)) :
    qiPair P j hj (read P j hj a) (read P (n-j) (Nat.sub_le n j) b) =
      constantCoeff (act b.val (act a.val (term P).val)) := by
  have h := Classical.choose_spec (pair_true P j hj) ((phi P j hj).rangeRestrict a)
    ((phi P (n-j) (Nat.sub_le n j)).rangeRestrict b)
  refine h.trans ?_
  change top hj (phi P j hj a) (phi P (n-j) _ b) = _
  rw [top_eq_mul, embed_phi, embed_phi, ← slotMap_mul, slotMap_apply, mul_comm, act_mul]
  rfl

variable {ι : Type*} [Fintype ι] (L : ι → Parent K n) (hn : 2 ≤ n)

def allReads (L : ι → Parent K n) (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n) : Op K n j →ₗ[K] readingSpace L univ j hj :=
  readings (ordinary L hn) univ j hj

def component (j : ℕ) (hj : j ≤ n) (i : ι) :
    range (allReads L hn j hj) →ₗ[K] Qi (L i) j hj where
  toFun x := (show ∀ t : (univ : Finset ι), Qi (L t) j hj from x.val) ⟨i,mem_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def middleForm (w : ι → K) (j : ℕ) (hj : j ≤ n) :
    range (allReads L hn j hj) →ₗ[K] Dual K (range (allReads L hn (n-j) (Nat.sub_le n j))) :=
  ∑ i, w i • (((qiPair (L i) j hj).toLinearMap.comp (component L hn j hj i)).compl₂
    (component L hn (n-j) (Nat.sub_le n j) i))

theorem middle_value (w : ι → K) (ht : TrueTable w L) (a : Op K n j) (b : Op K n (n-j)) :
    middleForm L hn w j hj ((allReads L hn j hj).rangeRestrict a)
        ((allReads L hn (n-j) (Nat.sub_le n j)).rangeRestrict b) =
      constantCoeff (act b.val (diff hj a (target K n)).val) := by
  rw [diff_val, ← (show PermExit1.eval w L = target K n from ht)]
  simp only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
    constantCoeff_smul, middleForm, LinearMap.sum_apply, LinearMap.smul_apply]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun x : K => w i • x) (qiPair_read (L i) j hj a b)

theorem middlePair [CharZero K] (w : ι → K) (ht : TrueTable w L) :
    rk (middleForm L hn w j hj) = (Cbin n j)^2 := by
  refine Eq.trans (rank_transfer (allReads L hn j hj).rangeRestrict _
    ((diff hj).flip (target K n)) (range_eq_top.mp (range_rangeRestrict _)) ?_)
    (board_basis K n j hj).2
  intro a
  rw [flip_apply, ← act_detect]
  constructor
  · intro h b
    rw [← middle_value j hj L hn w ht a b, h, LinearMap.zero_apply]
  · intro h
    apply LinearMap.ext
    rintro ⟨_, b, rfl⟩
    exact (middle_value j hj L hn w ht a b).trans (h b)

end PermExit1
