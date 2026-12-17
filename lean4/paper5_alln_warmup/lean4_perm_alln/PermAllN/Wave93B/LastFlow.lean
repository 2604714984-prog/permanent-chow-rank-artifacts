module
public import PermAllN.Wave93B.Nine

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem perfect730_2 :
    Pass ⟨7,3,0⟩ [1,1,1,4] 10 2 (fun _ => 14) (fun _ => 3) 0 := by
  exact ⟨[[(1,12),(2,30)],[(2,24),(3,36),(6,36),(7,54),(17,18)],[(4,3),(8,12),(11,40),(12,12),(18,17)],[(5,3),(13,4),(14,30),(20,5)],[(14,6),(15,18),(21,32)],[(9,3),(10,16),(11,14),(23,9)],[(10,20),(24,36)],[(13,5),(26,9)],[(16,3),(17,18),(18,21)],[(18,16),(19,12),(21,4),(22,18),(25,6)],[(20,4),(27,10)],[(25,12),(27,2)]],by decide +kernel⟩


theorem perfect640_2 :
    Pass ⟨6,4,0⟩ [1,1,2,2] 10 2 (fun _ => 14) (fun _ => 3) 0 := by
  exact ⟨[[(0,3),(1,24),(2,18),(3,24),(4,13),(9,2)],[(4,57),(5,24),(7,24),(10,7)],[(8,3),(11,11)],[(6,18),(12,32),(13,48),(20,14)],[(4,2),(14,6),(21,48)],[(15,12),(16,2)],[(9,10),(10,29),(11,1),(25,16)],[(16,4),(26,24)],[(12,4),(28,24)],[(17,12),(18,27),(19,8),(20,9)],[(18,9),(19,4),(22,6),(24,6),(27,3)],[(20,13),(23,12),(29,3)],[(25,2),(29,9),(30,3)]],by decide +kernel⟩


theorem perfect550_2 :
    Pass ⟨5,5,0⟩ [1,1,3] 10 2 (fun _ => 14) (fun _ => 3) 0 := by
  exact ⟨[[(0,15),(1,90),(2,35)],[(2,55),(3,15),(5,83),(9,57)],[(6,42)],[(4,30),(5,7),(6,3),(12,30)],[(7,3),(13,39)],[(8,30),(9,33),(10,7)],[(10,38),(11,3),(13,1)],[(13,5),(14,9)]],by decide +kernel⟩


def cancelFirst (p : List ℕ × ℤ) :=
  (p.1,if p.1=[1,1,0,0,0,0] then (0 : ℤ) else p.2)

theorem perfect544_2 : ∃ plan, check ⟨5,4,4⟩ [1,1,1,1,1]
    ((ledger [1,1,1,1,1] 2 (fun _ => 14) 0 10).map cancelFirst) plan
    (ledger [1,1,1,1,1] 4 (fun _ => 3) 0 10) = true := by
  exact ⟨[[(0,15),(1,30),(2,30),(3,30),(4,30),(5,5)],[(5,25),(9,26),(17,19)],[(6,30),(7,15),(10,25)],[(11,14)],[(12,30),(13,15),(20,25)],[(21,14)],[(14,14)],[(8,30),(9,4),(10,5),(11,1),(24,30)],[(25,14)],[(14,1),(15,3),(26,10)],[(28,14)],[(16,30),(17,11),(18,29)],[(19,14)],[(18,1),(19,1),(22,12)],[(20,5),(21,1),(22,3),(23,3),(28,1),(29,1)],[]],by decide +kernel⟩

theorem cancel_balance {f : List ℕ → ℚ} (hf : f [1,1,0,0,0,0]=0) (A : Bank) :
    balance f (A.map cancelFirst) = balance f A := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨s,a⟩ := p
    by_cases he : s=[1,1,0,0,0,0]
    · subst s
      simp [cancelFirst,hf,ih]
    simp [cancelFirst,he,ih]

variable {F H O : Finset (Face 10)}

theorem first_zero (hh : ({0,1} : Face 10) ∉ F) :
    density (indicator F) 0 [1,1,1,1,1] [1,1,0,0,0,0] = 0 := by
  have h0 : (blk 10 0 1).powersetCard 1 = {{0}} := by decide +kernel
  have h1 : (blk 10 1 1).powersetCard 1 = {{1}} := by decide +kernel
  simp [density,h0,h1,avg,indicator]
  rw [pair_comm] at hh
  apply Finset.eq_empty_of_forall_notMem
  intro X hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  have e : X = ∅ := Finset.mem_singleton.mp hx
  subst X
  exact hh he

theorem four_flow (hf : ∀ S ∈ F, S.card=2) (ho : ∀ S ∈ O, S.card=4)
    (hc : Covers F H O) (hg : GoodShape H ⟨5,4,4⟩) (hm : ({0,1} : Face 10) ∉ F) :
    14*F.card ≤ 3*O.card := by
  have hr : [1,1,1,1,1].sum ≤ 10 := by decide
  obtain ⟨plan,hp⟩ := perfect544_2
  have e := check_sound (f := density (indicator F) 0 [1,1,1,1,1])
    (fun s => density_nn _ (fun _ => by unfold indicator;split <;> simp) _ _ _)
    (freq_nn O _) (route_density hc (by unfold Shape.sorted;decide) hg hr) hp
  rw [cancel_balance (first_zero hm),cash _ hf hr _ (fun _ _ => rfl),
    cash _ ho hr (freq O _) (fun _ h => ite_eq_right h.ne')] at e
  exact_mod_cast e

end PermAllN.Wave93B

