module

public import PermExit1P3.Strict
public import PermExit1P3.Average

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset Real
open scoped Classical
variable {ι : Type*} {n : ℕ} {M : Finset ι} {r : Reads ι n}
namespace Split44

def A₁ (r : Reads ι n) (M : Finset ι) := r.before M ∪ r.hard M
def C (r : Reads ι n) (M : Finset ι) := A₁ r M ∪ r.small M

theorem pieces (r : Reads ι n) (M : Finset ι) (hn : 3 ≤ n) :
    A₁ r M ⊆ C r M ∧ C r M ⊆ M ∧ r.tail M ⊆ M ∧
    Disjoint (C r M) (r.tail M) ∧ C r M ∪ r.tail M = M := by
  obtain ⟨_,_,_,a,b⟩ := r.decompose M hn
  obtain ⟨h,k⟩ := union_subset_iff.mp (le_of_eq b)
  exact ⟨subset_union_left,h,k,a,b⟩

end Split44

open Split44 Book
structure Transport (ord : Split44 r M) (w : Book n M) where
  v : ι → ℝ
  bp : ι → ℝ
  bh : ι → ℝ
  gain : ι → ℝ
  J : ℝ
  bounds : ∀ i ∈ r.hard M, 0 ≤ v i ∧ v i ≤ layer n (primary n) ∧
    0 ≤ bp i ∧ bp i ≤ layer n (primary n) ∧ 0 ≤ bh i
  readsAt : ∀ (xs : List ι) i ys, ord.H ++ ord.B = xs ++ i::ys →
    let E := r.before M ∪ xs.toFinset
    v i = r.v E i ∧ bp i = w.k (insert i E) (primary n)-w.k E (primary n) ∧
      bh i = w.k (insert i E) (endW n true)-w.k E (endW n true)
  cap : 0 ≤ J ∧ J ≤ (n:ℝ)^4

namespace Transport
variable {ord : Split44 r M} {w : Book n M} (t : Transport ord w)

theorem scanAt (flag : Bool) (E : Finset ι) (xs : List ι) (i : ι) (ys : List ι)
    (h : r.scan flag E (xs++i::ys)) :
    r.high (E ∪ xs.toFinset) i ↔ flag = true := by
  induction xs generalizing E with
  | nil => simpa using h.1
  | cons j xs ih =>
    simpa [union_insert,insert_union] using ih (insert j E) h.2

theorem classify (i : ι) (hi : i ∈ r.hard M) :
    (i ∈ ord.H ↔ layer n (primary n) < 2*t.v i) ∧
    (i ∈ ord.B ↔ 2*t.v i ≤ layer n (primary n)) := by
  have left (h : i ∈ ord.H) : layer n (primary n) < 2*t.v i := by
    obtain ⟨l,y,e⟩ := List.append_of_mem h
    have g := (scanAt (r:=r) true (r.before M) l i y (e ▸ ord.high)).mpr rfl
    rw [(t.readsAt l i (y++ord.B) (by rw [e]; simp)).1]
    unfold Reads.high at g
    unfold layer
    exact_mod_cast g
  have right (h : i ∈ ord.B) : 2*t.v i ≤ layer n (primary n) := by
    obtain ⟨l,y,e⟩ := List.append_of_mem h
    have g := scanAt (r:=r) false (r.before M ∪ ord.H.toFinset) l i y (e ▸ ord.low)
    unfold Reads.high at g
    have no := not_lt.mp (fun h => Bool.false_ne_true (g.mp h))
    rw [(t.readsAt (ord.H++l) i y (by rw [e,List.append_assoc])).1,List.toFinset_append,
      ← union_assoc]
    unfold layer
    exact_mod_cast no
  rw [← ord.cover] at hi
  have h := List.mem_append.mp (List.mem_toFinset.mp hi)
  exact ⟨⟨left,fun g => h.resolve_right (fun a => g.not_ge (right a))⟩,
    ⟨right,fun g => h.resolve_left (fun a => (left a).not_ge g)⟩⟩

def theta := ∑ i ∈ r.hard M, min (t.v i) (layer n (primary n)-t.v i)
def psi := ∑ i ∈ r.hard M, min (t.bp i) (layer n (primary n)-t.bp i)
def low := ∑ i ∈ r.hard M, if i ∈ ord.B then t.bh i else 0
def Astar := (t.theta+t.psi)/layer n (primary n)+t.low/d n
def E := ∑ i ∈ r.hard M, t.gain i
def P₀ := (1-decay n)*(r.middle M).card+t.E/2

def q (r : Reads ι n) (w : Book n M) := w.k M (endW n true)-w.k (A₁ r M) (endW n true)
def increment (r : Reads ι n) (w : Book n M) (a : Bool) :=
  w.k (C r M) (endW n a)-w.k (A₁ r M) (endW n a)

theorem nonneg : 0 ≤ t.theta ∧ 0 ≤ t.psi ∧ 0 ≤ t.low ∧ 0 ≤ t.Astar := by
  have ht : 0 ≤ t.theta := sum_nonneg (fun i hi =>
    le_min (t.bounds i hi).1 (sub_nonneg.mpr (t.bounds i hi).2.1))
  have hp : 0 ≤ t.psi := sum_nonneg (fun i hi =>
    le_min (t.bounds i hi).2.2.1 (sub_nonneg.mpr (t.bounds i hi).2.2.2.1))
  have hl : 0 ≤ t.low := by
    unfold low
    apply sum_nonneg
    intro i hi
    split
    · exact (t.bounds i hi).2.2.2.2
    · exact le_rfl
  exact ⟨ht,hp,hl,by unfold Astar layer d; positivity⟩

theorem increases (r : Reads ι n) (w : Book n M) (hn : 3 ≤ n) :
    0 ≤ q r w ∧ (∀ a, 0 ≤ increment r w a ∧ 0 ≤ w.kappa (C r M) a) ∧
    q r w = increment r w true+w.kappa (C r M) true := by
  obtain ⟨a,b,_⟩ := pieces r M hn
  have k (i : Bool) : endW n i ≤ n := by unfold endW; split <;> omega
  exact ⟨sub_nonneg.mpr (w.mono _ _ (a.trans b) (Subset.refl _) _ (k true)),
    fun i => ⟨sub_nonneg.mpr (w.mono _ _ a b _ (k i)),
      sub_nonneg.mpr (w.mono _ _ b (Subset.refl _) _ (k i))⟩,
    by unfold q increment kappa; ring⟩

def fee (i : ι) :=
  (min (t.v i) (layer n (primary n)-t.v i)+min (t.bp i) (layer n (primary n)-t.bp i)) /
    layer n (primary n) + (if i ∈ ord.B then t.bh i else 0)/d n

structure Projection where
  Rdag : ℝ
  err : ℝ
  elim : HighElimination ord.H.toFinset n (primary n)
    (w.gap (r.before M) (primary n)) Rdag t.theta t.psi
  positive : 0 ≤ err
  error : err ≤ t.J*t.theta+t.low+q r w
  boards : BoardRead n (primary n) Rdag t.J err
  joint : w.gap (A₁ r M) (primary n) ≤ t.J*q r w
  trueRank : ι → ℝ
  kernel : ℝ
  bound : kernel = ∑ i ∈ ord.H.toFinset, (trueRank i-t.v i)
  position : ∀ i ∈ r.hard M, t.fee i ≤ 100*(n:ℝ)^2*t.gain i

structure Marked : Prop where
  before : w.gap (r.before M) (primary n)/d n ≤ L_n_cost n*(t.Astar+q r w/d n)
  after : w.gap (A₁ r M) (primary n) ≤ t.J*q r w
  poly : t.Astar/(100*(n:ℝ)^2) ≤ t.E
  exponential : exp (-8*√n)*t.Astar ≤ t.E

theorem mark24 (c : WBoardScale n) (a : t.Projection) : t.Marked := by
  have hn := c.window.n3
  have h : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨ht,hp,hl,hs⟩ := t.nonneg
  have k := markGap (s := c.each true) (A:=t.Astar) a.elim ht hp hl (increases r w hn).1
    t.cap.1 t.cap.2 a.positive a.error (boardEstimate (c.each true) a.boards t.cap.1 a.positive) a.joint (by
      unfold Astar d primary layer; rw [c.window.ends])
  rw [← c.window.ends] at k
  have m := sum_le_sum a.position
  have eq : ∑ i ∈ r.hard M, t.fee i = t.Astar := by
    simp only [fee,sum_add_distrib,div_eq_mul_inv,← sum_mul,Astar,theta,psi,low]
  rw [eq,← mul_sum] at m
  have poly : t.Astar/(100*(n:ℝ)^2) ≤ t.E :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact m)
  refine ⟨k.1,k.2,poly,?_⟩
  rw [show -8*√n = -(8*√n) by ring,exp_neg,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_left hs (by positivity) c.absorb).trans poly

end Transport
end PermExit1P3
