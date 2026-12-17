module

public import PermExit1.F4Row

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def plus (n : ℕ) : SigmaN n := ⟨fun _ => true, fun _ _ => rfl⟩

def normal (s : SigmaN n) (b : K) (h : Repl K n) := b • base K s + expand s h

theorem split_expansion (s : SigmaN n) (h : Repl K n) (ho : OffColumnZero h)
    (t : Fin n → K) (z : Fin n) (ht : ∀ j a, gap s h z j a = t a) :
    expand s h = normal s (∑ j, ratio s h j z) (canonical s t) := by
  rw [normal,expand,expand,sum_smul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : h j = ratio s h j z • signParent s (fun _ => (1 : Kˣ)) false j +
      canonical s t j := by
    funext g
    obtain ⟨a,k⟩ := g
    by_cases hk : j = k
    · subst k
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,signParent, Bool.false_eq_true,
        ↓reduceIte, Units.val_one,one_mul,canonical,← ht j a,gap,ratio]
      linear_combination - h j (a,j) * rowSign_sq K s a
    · simp [canonical,ho j k hk a,signParent,Ne.symm hk]
  rw [he,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,add_mul,smul_mul_assoc]
  have hf : (linear K n (signParent s (fun _ => (1 : Kˣ)) false j)).val = factor K s j := by
    simp [linear_apply,Fintype.sum_prod_type,signParent,ite_smul,factor]
  rw [hf,factor_mul]

def hat (f : SigmaN n → K) (A : Finset (Fin n)) :=
  (∑ s, Char.chi K A s * f s) / (G n : K)

variable [CharZero K]

theorem hat_const (n3 : 3 ≤ n) (a : K) (A : Finset (Fin n))
    (ha : (⟨0,by omega⟩ : Fin n) ∉ A) :
    hat (fun _ => a) A = if A = ∅ then a else 0 := by
  have he := Char.orthogonal K n3 A ∅ ⟨ha,notMem_empty _⟩
  simp only [show Char.chi K ∅ = (fun _ : SigmaN n => 1) from funext fun _ => prod_empty,
    mul_one] at he
  rw [hat,← sum_mul,he]
  split <;> simp [G_ne K n]

theorem rigidity (n3 : 3 ≤ n) (x : Rel (standard (@T K _ n))) :
    let z : Fin n := ⟨0,by omega⟩
    ∃ t : Fin n → K, t z = 0 ∧ ∀ s, (x.val s).val =
      signWeight K s • normal s (-(∑ a,t a)) (canonical s t) := by
  intro z
  choose h hh using fun s => expansion s ((signWeight K s)⁻¹ • (x.val s).val)
    ((T _).smul_mem _ (x.val s).property)
  have hx (s) : (x.val s).val = signWeight K s • expand s (h s) := by
    rw [← hh,smul_inv_smul₀ (weight_ne K s)]
  have hz : Vanish h := by
    unfold Vanish
    simp_rw [← hx]
    exact x.property
  let t := gap (plus n) (h (plus n)) z z
  have ht (s j a) : gap s (h s) z j a = t a :=
    (gap_column n3 h hz z rfl a s j z).trans (gap_const n3 h hz z a s _ z)
  let b := fun s => ∑ j, ratio s (h s) j z
  have he (s) : expand s (h s) = normal s (b s) (canonical s t) :=
    split_expansion s _ (off_zero n3 h hz s) _ z (ht s)
  have hb : ∑ s, signWeight K s • (b s • base K s) + (∑ a,t a) • (target K n).val = 0 := by
    unfold Vanish at hz
    simp only [he,normal,canon_expand,smul_add,sum_add_distrib,row_relation n3] at hz
    exact hz
  have hc : ∑ s, (signWeight K s * (b s + ∑ a,t a)) • base K s = 0 := by
    simp only [mul_add,add_smul,mul_smul,sum_add_distrib]
    simp_rw [smul_comm (signWeight K _) (∑ a,t a), ← Finset.smul_sum]
    rw [show (∑ s : SigmaN n, signWeight K s • base K s) = (target K n).val from glynn_sum K n (by omega)]
    exact hb
  refine ⟨t,sub_self _,fun s => ?_⟩
  have hs := (mul_eq_zero.mp (base_free (by omega) _ hc s)).resolve_left (weight_ne K s)
  rw [hx,he,eq_neg_of_add_eq_zero_left hs]

def CommonVector (h : SigmaN n → Repl K n) :=
  ∀ s j k a, h s j (a,j) = h s k (a,k)

def tangentRow (z : Fin n) (h : SigmaN n → Repl K n) (a : Fin n) (s : SigmaN n) :=
  ratio s (h s) z a

def Coordinates (n3 : 3 ≤ n) (x : Rel (standard (@T K _ n)))
    (p : (SigmaN n → K) × (SigmaN n → Repl K n)) : Prop :=
  let z : Fin n := ⟨0,by omega⟩
  let t := tangentRow z p.2
  (∀ s, (signWeight K s)⁻¹ • (x.val s).val = normal s (p.1 s) (p.2 s)) ∧
  (∀ s j, p.2 s j (z,j) = 0) ∧ (∀ s, OffColumnZero (p.2 s)) ∧ CommonVector p.2 ∧
  (∀ A : Finset (Fin n), z ∉ A → A ≠ ∅ → hat p.1 A = 0 ∧ ∀ a, hat (t a) A = 0) ∧
  (∀ s, t z s = 0) ∧ hat p.1 ∅ + ∑ a, hat (t a) ∅ = 0

theorem unique_normal (n3 : 3 ≤ n) (s : SigmaN n) (b c : K) (u v : Fin n → K)
    (z : Fin n) (hu : u z = 0) (hv : v z = 0)
    (he : normal s b (canonical s u) = normal s c (canonical s v)) : b = c ∧ u = v := by
  have h (a : Fin n) : b + (n : K)*u a = c + (n : K)*v a := by
    have hh := congrArg (atGrid (fun _ => spot K a)) he
    simp only [normal,canon_expand,map_add,map_smul,smul_eq_mul,base_at,rowAct_at,← add_mul] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ (sign_ne K s a)) hh
  have bc : b = c := by simpa [hu,hv] using h z
  subst c
  exact ⟨rfl,funext fun a => mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
    (add_left_cancel (h a))⟩

theorem coordinates (n3 : 3 ≤ n) (x : Rel (standard (@T K _ n))) :
    ∃! p, Coordinates n3 x p := by
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨t,ht,he⟩ := rigidity n3 x
  let b := -(∑ a,t a)
  let h := fun s => canonical s t
  have hr (a) : tangentRow z h a = fun _ => t a := funext fun s => canon_ratio s t z a
  refine ⟨(fun _ => b,h),?_,?_⟩
  · change t z = 0 at ht
    refine ⟨fun s => ?_,fun s j => ?_,fun s => canon_off s t,fun s j k a => by simp [h,canonical],
      fun A ha hne => ?_,fun s => ?_,?_⟩
    · rw [he,inv_smul_smul₀ (weight_ne K s)]
    · change canonical s t j (z,j) = 0
      simp [canonical,ht]
    · exact ⟨by rw [hat_const n3 _ _ ha,ite_eq_right hne],fun a => by
        change hat (tangentRow z h a) A = 0
        rw [hr,hat_const n3 _ _ ha,ite_eq_right hne]⟩
    · exact (canon_ratio s t z z).trans ht
    · change hat (fun _ => b) ∅ + ∑ a,hat (tangentRow z h a) ∅ = 0
      simp only [hr,hat_const n3 _ _ (notMem_empty _),↓reduceIte,b,neg_add_cancel]
  · rintro ⟨c,g⟩ ⟨hc,hz,ho,hm,_⟩
    change CommonVector g at hm
    change ∀ s, OffColumnZero (g s) at ho
    have hg (s) : g s = canonical s (tangentRow z g · s) := by
      funext j p
      obtain ⟨a,k⟩ := p
      by_cases hj : j = k
      · subst k
        simp [canonical,tangentRow,ratio,mul_assoc,rowSign_sq,hm s j z a]
      · simp [canonical,Ne.symm hj,ho s j k hj a]
    have eq (s) : c s = b ∧ (tangentRow z g · s) = t := by
      apply unique_normal n3 s _ _ _ _ z _ ht
      · rw [← hg,← hc,he,inv_smul_smul₀ (weight_ne K s)]
      · change g s z (z,z) * _ = 0
        rw [show g s z (z,z) = 0 from hz s z,zero_mul]
    exact Prod.ext (funext fun s => (eq s).1) (funext fun s => by change g s = h s; rw [hg,(eq s).2])

theorem tanCoordinates [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (comp : Complete L univ) (τ : ∀ i, ↥(family T L i)) (zero : ∑ i, (τ i).val = 0) :
    ∃! p, Coordinates n3 ((normalFrame L comp).eT.symm ⟨τ,zero⟩) p :=
  coordinates n3 _

end PermExit1.F4_Chi.Kernel
