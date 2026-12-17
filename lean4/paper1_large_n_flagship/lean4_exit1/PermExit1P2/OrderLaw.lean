module

public import PermExit1P2.AllScales
public import PermExit1P2.Prefix
public import PermExit1P2.HeadCosts

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s b t : ℕ} {c : ℝ}

namespace Initial

variable {α : Type u}

def avg (S : Finset α) (F : α → ℝ) := (∑ i ∈ S, F i)/S.card

theorem avgMono (S : Finset α) {f g : α → ℝ} (h : ∀ i ∈ S, f i ≤ g i) :
    avg S f ≤ avg S g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avgEq (S : Finset α) {f g : α → ℝ} (h : ∀ i ∈ S, f i = g i) :
    avg S f = avg S g := by unfold avg;rw [sum_congr rfl h]

theorem avgConst {S : Finset α} (h : S.Nonempty) (a : ℝ) : avg S (fun _ => a) = a := by
  have d := card_pos.mpr h
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem avgScale (S : Finset α) (a : ℝ) (f : α → ℝ) :
    avg S (fun i => a*f i) = a*avg S f := by rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avgAdd (S : Finset α) (f g : α → ℝ) :
    avg S (fun i => f i+g i) = avg S f+avg S g := by rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avgSub (S : Finset α) (f g : α → ℝ) :
    avg S (fun i => f i-g i) = avg S f-avg S g := by rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avgNonneg (S : Finset α) {f : α → ℝ} (h : ∀ i ∈ S, 0 ≤ f i) :
    0 ≤ avg S f := div_nonneg (sum_nonneg h) (by positivity)

abbrev History (n : ℕ) := List (Fin n)

def rest (r : History n) : Flags n := r.toFinsetᶜ

def more (r : History n) : Finset (History n) := (rest r).image (fun i => i::r)

def orders (n : ℕ) : ℕ → Finset (History n)
  | 0 => {[]}
  | k+1 => (orders n k).biUnion more

theorem ordered (r : History n) (hr : r ∈ orders n t) :
    r.Nodup ∧ r.length=t ∧ r.toFinset.card=t ∧ (rest r).card = n-t := by
  suffices r.Nodup ∧ r.length=t by
    obtain ⟨a,h⟩ := this
    have e := (List.toFinset_card_of_nodup a).trans h
    exact ⟨a,h,e,by rw [rest,card_compl,Fintype.card_fin,e]⟩
  induction t generalizing r with
  | zero =>
    simp only [orders,mem_singleton] at hr
    simp [hr]
  | succ k ih =>
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨d,e⟩ := ih p hp
    exact ⟨List.nodup_cons.mpr ⟨by simpa [rest] using hi,d⟩,by simp [e]⟩

theorem ordersNE (h : t ≤ n) : (orders n t).Nonempty := by
  induction t with
  | zero => exact singleton_nonempty _
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih (by omega)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (rest r).card by rw [(ordered r hr).2.2.2];omega)
    exact ⟨i::r,mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨i,hi,rfl⟩⟩⟩

theorem orderSum (F : History n → ℝ) (t : ℕ) :
    ∑ r ∈ orders n (t+1), F r = ∑ r ∈ orders n t, ∑ i ∈ rest r, F (i::r) := by
  rw [orders,sum_biUnion]
  · apply sum_congr rfl
    intro r _
    exact sum_image (fun i _ j _ e => (List.cons.inj e).1)
  intro r _ u _ h
  apply disjoint_left.mpr
  intro v a d
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,e⟩ := mem_image.mp d
  exact h (List.cons.inj e).2.symm

theorem orderStep (F : History n → ℝ) (t : ℕ) :
    avg (orders n (t+1)) F =
      avg (orders n t) (fun r => avg (rest r) (fun i => F (i::r))) := by
  have e := orderSum (n:=n) (fun _ => 1) t
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  rw [sum_congr rfl (fun r hr => congrArg Nat.cast (ordered r hr).2.2.2),sum_const,nsmul_eq_mul] at e
  rw [avg,orderSum,e,avg,div_mul_eq_div_div,div_right_comm]
  congr 1
  simp only [avg,div_eq_mul_inv]
  rw [sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [(ordered r hr).2.2.2]

theorem totalStep (L : Parent K n) (r : History n) (k : ℕ) (h : k < (rest r).card) :
    avg (rest r) (fun i => totalMean L (i::r).toFinset k) = totalMean L r.toFinset (k+1) := by
  have a := averagePins (rest r) (fun T => nullity L (r.toFinset ∪ T)) k h
  have b : 0 < (rest r).card := by omega
  rw [avg,div_eq_iff (by positivity : ((rest r).card:ℝ) ≠ 0),mul_comm]
  apply Eq.trans _ a
  refine sum_congr rfl fun i _ => ?_
  have e : (insert i r.toFinset)ᶜ = (rest r).erase i := by ext; simp [rest]
  simp only [totalMean,List.toFinset_cons,e,insert_union,union_insert]

theorem totalOrder (L : Parent K n) (t k : ℕ) (h : t+k ≤ n) :
    avg (orders n t) (fun r => totalMean L r.toFinset k) = totalMean L ∅ (t+k) := by
  induction t generalizing k with
  | zero => simp [avg,orders]
  | succ t ih =>
    rw [orderStep,show t+1+k=t+(k+1) by omega,← ih (k+1) (by omega)]
    exact avgEq _ (fun r hr => totalStep L r k (by rw [(ordered r hr).2.2.2];omega))


