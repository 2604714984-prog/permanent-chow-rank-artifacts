module
public import PermAllN.Wave93B.Transport

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem slope650_1 :
    Pass ⟨6,5,0⟩ [1,1,3,1] 11 1 (fun _ => 137) (fun _ => 10) 0 := by
  exact ⟨[[(0,100),(1,93),(2,300),(3,150),(4,42)],[(1,7),(5,30),(8,50),(13,50)],[(4,108),(6,10),(9,150),(10,30),(14,113)],[(7,100),(11,30),(17,7)],[(12,100),(14,37)]],by decide +kernel⟩

theorem slope650_2 :
    Pass ⟨6,5,0⟩ [1,1,3,1] 11 2 (fun _ => 274) (fun _ => 47) 0 := by
  exact ⟨[[(0,235),(1,470),(2,1410),(3,555),(8,25),(15,45)],[(3,785),(5,585)],[(4,1410),(5,120),(6,235),(10,1340),(11,705),(17,300)],[(3,70),(7,47),(18,705)],[(12,705),(13,117)],[(8,445),(9,455),(22,470)],[(9,15),(13,24),(23,235)],[(10,70),(14,47),(24,705)],[(15,425),(16,337),(17,608)],[(16,133),(20,141)],[(17,502),(19,320)],[(25,141),(26,133)]],by decide +kernel⟩

end PermAllN.Wave93B

