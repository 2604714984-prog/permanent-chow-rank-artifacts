module

public import PermExit1P3.Full

@[expose] public section
noncomputable section
namespace PermExit1P3

open Book Split44 Finset Transport
open scoped Classical
variable {ι : Type*} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M}

theorem centralBatch (win : WWindowBounds n) (X : Finset ι)
    (restrictPair : w.z (M \ X) (n/2)+w.k M (endW n true)-w.k X (endW n true) ≤
      (∑ i ∈ M,w.H i)-(∑ i ∈ X,w.H i))
    (subadd : w.z M (n/2) ≤ w.z (M \ X) (n/2)+w.z X (n/2)) (pair : w.Pairing) :
    -endCost X w-w.sigma ≤ -(↑X.card:ℝ)+w.c X (n/2)/d n := by
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have e : w.T X = X.card*d n-∑ i ∈ X,w.H i := by simp [T,d,sum_sub_distrib]
  have c : w.z M (endW n true) = w.k M (endW n true)+(d n)^2 := by
    rw [z,pair.fill _ (by unfold endW; split <;> omega)]
    unfold layer d
    rw [win.ends]
  rw [endCost,sigma,e,c]
  field_simp
  have ex : w.z X (n/2) = w.k X (n/2)+w.c X (n/2) := rfl
  rw [ex] at subadd
  linarith

namespace Transport
variable (t : Transport ord w)

structure BandInput : Prop where
  identity : t.E = (w.T (A₁ r M)-w.T (r.before M))/d n +
    lateSum n (headAt n) (arrow
      (fun i => normK w (A₁ r M) i - normK w (r.before M) i)
      (fun i => normC w (A₁ r M) i - normC w (r.before M) i))

theorem chargeBand (win : WWindowBounds n) (b : t.BandInput) :
    w.Xi (A₁ r M)-w.Xi (r.before M) ≤ -t.E +
    beta n (headAt n)*(w.gap (r.before M) (primary n)/d n) := by
  let A := A₁ r M
  let B := r.before M
  let s := headAt n
  obtain ⟨u,v,_⟩ := pieces r M win.n3
  have sub : A ⊆ M := u.trans v
  have sb : B ⊆ A := subset_union_left
  have e := outsideCompare win w B A (sb.trans sub) sub s
  have valid (a : Bool) : s (endW n a) ≤ endW n a ∧ s (endW n a)%2=endW n a%2 := by
    apply (alignSpec _).2.2
    unfold endW; split <;> omega
  have start : 0 ≤ startSum n s (fun i => normK w A i - normK w B i) := by
    apply sum_nonneg
    intro a _
    have j := (valid a).1.trans (show endW n a ≤ n by unfold endW; split <;> omega)
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (w.mono _ _ sb sub _ j) (layerPos j).le)
  have dlt : endSum n (fun i => normK w A i - normK w B i) =
      endSum n (normK w A)-endSum n (normK w B) := by unfold endSum; ring
  have k := b.identity
  rw [lateArrow _ _ _ valid,lateDifference,dlt,endNorm win,endNorm win,sub_div] at k
  have a := splitContact (n:=n) s (normC w A)
  have f := splitContact (n:=n) s (normC w B)
  unfold Xi
  simp only [add_div] at k ⊢
  unfold s A B at *
  unfold normC at a f e k
  linarith only [a,f,e,k,start]

end Transport
end PermExit1P3
