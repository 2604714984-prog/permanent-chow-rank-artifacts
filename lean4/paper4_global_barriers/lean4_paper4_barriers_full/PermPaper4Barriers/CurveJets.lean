module
public import PermPaper4Barriers.CurveBatch
public import PermPaper4Barriers.CurveLift
public import PermPaper4Barriers.CurveMinor

open Finset Module MvPolynomial
open scoped Classical
noncomputable section
namespace PermPaper4Barriers.CurveA
open Curve
@[expose] public section
variable {n : ℕ} (K : Type) [Field K]

def jet (hn : 4 ≤ n) (J : Columns n 3) (r : Fin 4) : Form n K :=
  let u := pick J
  if r = 0 then base K hn u.a u.b u.c else
  if r = 1 then first K hn u.a u.b u.c else
  if r = 2 then second K hn u.a u.b u.c else mixed K hn u.a u.b u.c

def detector (i j k a b c : Fin n) (p : Fin n × Fin n) : K :=
  if p = (i,a) ∨ p = (j,b) ∨ p = (k,c) then 1 else 0

def jetProbe (hn : 4 ≤ n) (J : Columns n 3) (r : Fin 4) : Fin n × Fin n → K :=
  let u := pick J
  let z : Fin n := ⟨0,by omega⟩
  let x : Fin n := ⟨1,by omega⟩
  let y : Fin n := ⟨2,by omega⟩
  detector K z (if r = 3 then x else z)
    (if r = 0 then z else if r = 1 then x else y) u.a u.b u.c

def lastProbe (hn : 4 ≤ n) (J : Columns n 3) : Fin n × Fin n → K :=
  detector K ⟨0,by omega⟩ ⟨0,by omega⟩ ⟨3,by omega⟩ (pick J).a (pick J).b (pick J).c

variable (hn : 4 ≤ n)

set_option maxHeartbeats 900000 in
theorem diagonal (J : Columns n 3) (r s : Fin 4) :
    eval (jetProbe K hn J r) (jet K hn J s) = if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;>
    simp [jetProbe,jet,detector,base,first,second,singleRow,mixed,Fin.mk.injEq,
      (pick J).ab,(pick J).ac,(pick J).bc,Ne.symm (pick J).ab,Ne.symm (pick J).ac,Ne.symm (pick J).bc]

theorem off (i j k : Fin n) (J T : Columns n 3) (h : T ≠ J) (s : Fin 4) :
    eval (detector K i j k (pick J).a (pick J).b (pick J).c) (jet K hn T s) = 0 := by
  have hs : ¬ T.val ⊆ J.val := fun hs =>
    h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [J.property,T.property])))
  obtain ⟨d,hd,he⟩ := not_subset.mp hs
  have hz (l : Fin n) : detector K i j k (pick J).a (pick J).b (pick J).c (l,d) = 0 := by
    rw [(pick J).cols] at he
    simp only [mem_insert,mem_singleton,not_or] at he
    simp [detector,he.1,he.2.1,he.2.2]
  rw [(pick T).cols] at hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl <;> unfold jet <;> split_ifs <;>
    simp [base,first,second,singleRow,mixed,hz]

theorem last_zero (J T : Columns n 3) (r : Fin 4) :
    eval (lastProbe K hn J) (jet K hn T r) = 0 := by
  by_cases h : T = J
  · subst T
    fin_cases r <;> simp [lastProbe,jet,detector,base,first,second,singleRow,mixed,Fin.mk.injEq,
      (pick J).ab,(pick J).ac,(pick J).bc,Ne.symm (pick J).ab,Ne.symm (pick J).ac,Ne.symm (pick J).bc]
  exact off K hn _ _ _ J T h r

theorem last_one (J : Columns n 3) :
    eval (lastProbe K hn J) (third K hn (pick J).a (pick J).b (pick J).c) = 1 := by
  simp [lastProbe,third,singleRow,detector,Fin.mk.injEq,
      (pick J).ab,(pick J).ac,(pick J).bc,Ne.symm (pick J).ab,Ne.symm (pick J).ac,Ne.symm (pick J).bc]

theorem independent_jets : LinearIndependent K
    (fun p : Columns n 3 × Fin 4 => jet K hn p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf p
  obtain ⟨J,r⟩ := p
  have he := congrArg (eval (jetProbe K hn J r)) hf
  rw [map_sum,map_zero,sum_eq_single_of_mem (J,r) (mem_univ _)] at he
  · simpa [smul_eq_C_mul,diagonal] using he
  rintro ⟨T,s⟩ _ h
  rw [smul_eq_C_mul,map_mul]
  apply mul_eq_zero_of_right
  by_cases ht : T = J
  · subst T
    have : r ≠ s := by rintro rfl; contradiction
    simp [diagonal,this]
  exact off K hn _ _ _ J T ht s

variable [CharZero K]

def small (n : ℕ) : Finset (Signs n) := {mask n 0, mask n 1, mask n 2}

def mid (n m : ℕ) := insert (mask n m) (small n)

omit [CharZero K] in
theorem triple_in (J : Columns n 3) {m : ℕ} {S : Finset (Signs n)} (h : mask n m ∈ S) :
    generic (triple K (pick J).a (pick J).b (pick J).c m) ∈ space K 3 S := by
  refine Submodule.subset_span ⟨(J,⟨_,h⟩),?_⟩
  dsimp only
  rw [pick_prod]
  rfl

theorem members (J : Columns n 3) {S : Finset (Signs n)} (h : small n ⊆ S) :
    base K hn (pick J).a (pick J).b (pick J).c ∈ limit K 3 S ∧
    first K hn (pick J).a (pick J).b (pick J).c ∈ limit K 3 S ∧
    second K hn (pick J).a (pick J).b (pick J).c ∈ limit K 3 S ∧
    (mask n 3 ∈ S ∨ mask n 7 ∈ S → mixed K hn (pick J).a (pick J).b (pick J).c ∈ limit K 3 S) ∧
    (mask n 3 ∈ S → mask n 7 ∈ S → third K hn (pick J).a (pick J).b (pick J).c ∈ limit K 3 S) := by
  obtain ⟨h0,h1,h2,hx,hy⟩ := lifts K hn (pick J).a (pick J).b (pick J).c (space K 3 S)
    (triple_in K J (h (by simp [small]))) (triple_in K J (h (by simp [small])))
    (triple_in K J (h (by simp [small])))
  exact ⟨h0,h1,h2,fun he => hx (he.imp (triple_in K J) (triple_in K J)),
    fun h3 h7 => hy (triple_in K J h3) (triple_in K J h7)⟩

include hn in
theorem four_span {m : ℕ} (hm : m = 3 ∨ m = 7) :
    limit K 3 (mid n m) = Submodule.span K
      (Set.range (fun p : Columns n 3 × Fin 4 => jet K hn p.1 p.2)) := by
  have := limit_finite K 3 (mid n m)
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,s⟩,rfl⟩
    have h : mask n 3 ∈ mid n m ∨ mask n 7 ∈ mid n m := by
      rcases hm with rfl|rfl <;> simp [mid]
    obtain ⟨h0,h1,h2,hx,_⟩ := members K hn J (subset_insert (mask n m) (small n))
    fin_cases s
    · exact h0
    · exact h1
    · exact h2
    · exact hx h
  rw [finrank_span_eq_card (independent_jets K hn),Fintype.card_prod,Fintype.card_fin]
  refine (cap K 3 (mid n m)).trans (Nat.mul_le_mul_left _ ?_)
  unfold mid small
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))

end
end PermPaper4Barriers.CurveA
