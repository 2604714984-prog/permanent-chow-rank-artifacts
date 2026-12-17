module
public import PermAllN.Wave93B.Rates47
public import PermAllN.Wave93B.SelectTwelve

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
theorem ten800_2 :
    Pass ⟨8,0,0⟩ [1,7] 10 2 (fun _ => 175) (fun _ => 38) 0 := by
  exact ⟨[[(2,175)],[(2,623),(3,1827)],[(3,833),(4,1330),(7,1512)],[(6,266),(7,84)],[(8,1225)]],by decide +kernel⟩

theorem ten730_2 :
    Pass ⟨7,3,0⟩ [1,1,1,4] 10 2 (fun _ => 175) (fun _ => 38) 0 := by
  exact ⟨[[(1,152),(2,373)],[(2,311),(3,456),(6,456),(7,684),(17,193)],[(4,38),(8,152),(11,523),(12,152),(18,185)],[(5,38),(13,53),(14,373),(20,61)],[(14,83),(15,228),(21,389)],[(9,38),(10,212),(11,161),(23,114)],[(10,244),(24,456)],[(13,61),(26,114)],[(16,38),(17,263),(18,224)],[(18,275),(19,152),(21,67),(22,206)],[(20,53),(22,22),(27,100)],[(25,175)]],by decide +kernel⟩

theorem ten640_2 :
    Pass ⟨6,4,0⟩ [1,1,2,2] 10 2 (fun _ => 175) (fun _ => 38) 0 := by
  exact ⟨[[(0,38),(1,304),(2,228),(3,304),(4,160),(9,16)],[(4,736),(5,304),(7,304),(10,56)],[(8,38),(11,137)],[(6,228),(12,410),(13,608),(20,154)],[(4,16),(14,76),(21,608)],[(15,152),(16,23)],[(9,136),(10,400),(11,15),(25,149)],[(16,53),(26,297)],[(12,46),(28,304)],[(17,152),(18,363),(19,92),(20,93)],[(18,93),(19,60),(22,76),(24,76),(26,7),(27,38)],[(20,209),(23,141)],[(25,79),(29,96)]],by decide +kernel⟩

theorem ten550_2 :
    Pass ⟨5,5,0⟩ [1,1,3] 10 2 (fun _ => 175) (fun _ => 38) 0 := by
  exact ⟨[[(0,190),(1,1140),(2,420)],[(2,720),(3,190),(5,1070),(9,645)],[(6,525)],[(4,380),(5,70),(6,45),(12,380)],[(7,38),(13,487)],[(8,380),(9,495)],[(10,525)],[(13,83),(14,92)]],by decide +kernel⟩

theorem ten544_2 :
    Pass ⟨5,4,4⟩ [1,1,1,1,1] 10 2 (fun _ => 175) (fun _ => 38) 0 := by
  exact ⟨[[(0,190),(1,379),(2,380),(3,380),(4,380),(5,40),(16,1)],[(1,1),(5,340),(9,354),(17,180)],[(6,380),(7,190),(10,305)],[(11,175)],[(12,380),(13,190),(20,305)],[(21,175)],[(14,175)],[(8,380),(9,26),(10,75),(11,15),(24,379)],[(25,175)],[(14,15),(15,38),(26,122)],[(28,175)],[(16,379),(17,200),(18,296)],[(19,175)],[(18,84),(19,15),(22,76)],[(20,75),(21,15),(22,85)],[(24,1),(25,15),(26,68),(27,38),(28,15),(29,38)]],by decide +kernel⟩

theorem twelve900_1 :
    Pass ⟨9,0,0⟩ [1,8] 12 1 (fun _ => 192) (fun _ => 11) 0 := by
  exact ⟨[[(0,11),(1,231),(2,301),(4,33)],[(1,33),(2,623),(3,616),(5,264)],[(6,192)]],by decide +kernel⟩

def Fits7 (h : Shape) := h = ⟨8,0,0⟩ ∨ h = ⟨7,3,0⟩ ∨ h = ⟨6,4,0⟩ ∨
  h = ⟨5,5,0⟩ ∨ h = ⟨5,4,4⟩

variable {H : Finset (Face n)}

theorem classify7 (hn : 4 ≤ n) (hh : ∀ S ∈ H, S.card = 2)
    (hu : Up H) (hm : n.choose 2 - H.card ≤ 7) : ∃ h, Fits7 h ∧ GoodShape H h := by
  let a := (missing H ⟨0,by omega⟩).card
  let b := (missing H ⟨1,by omega⟩).card
  let c := (missing H ⟨2,by omega⟩).card
  let d := (missing H ⟨3,by omega⟩).card
  have he : a+b+c+d ≤ 7 := (rows_bound H hn hh).trans hm
  have aux (p q r : ℕ) (hf : Fits7 ⟨p,q,r⟩)
      (hp : a < p) (hq : min a (b+1) < q ∨ b=0)
      (hr : min (min a (b+1)) (c+2) < r ∨ c=0 ∨ b ≤ 1) :
      ∃ h, Fits7 h ∧ GoodShape H h := by
    refine ⟨_,hf,?_⟩
    intro x y hxy hx
    by_contra hy
    have h₀ : y.val ≤ a+0 := missing_lb hu hxy hy ⟨0,by omega⟩ (Nat.zero_le _)
    have h₁ : 1 ≤ x.val → y.val ≤ b+1 := fun h => missing_lb hu hxy hy ⟨1,by omega⟩ h
    have h₂ : 2 ≤ x.val → y.val ≤ c+2 := fun h => missing_lb hu hxy hy ⟨2,by omega⟩ h
    have h₃ : 3 ≤ x.val → y.val ≤ d+3 := fun h => missing_lb hu hxy hy ⟨3,by omega⟩ h
    simp only [Shape.cut] at hx
    split_ifs at hx <;> omega
  by_cases hb : b=0
  · exact aux 8 0 0 (by unfold Fits7;tauto) (by omega) (by omega) (by omega)
  by_cases ha : a ≥ 6 ∨ b=1
  · exact aux 7 3 0 (by unfold Fits7;tauto) (by omega) (by omega) (by omega)
  by_cases hc : c=0
  · by_cases hh' : b ≤ 2 ∨ a ≤ 3
    · exact aux 6 4 0 (by unfold Fits7;tauto) (by omega) (by omega) (by omega)
    exact aux 5 5 0 (by unfold Fits7;tauto) (by omega) (by omega) (by omega)
  exact aux 5 4 4 (by unfold Fits7;tauto) (by omega) (by omega) (by omega)

end PermAllN.Wave93B

