module
public import PermAllN.Wave93B.Transport

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem slope830_1 :
    Pass ⟨8,3,0⟩ [1,1,1,5] 11 1 (fun _ => 137) (fun _ => 10) 0 := by
  exact ⟨[[(0,10),(1,150),(2,251)],[(2,49),(3,100),(5,150),(6,100),(8,73),(9,100),(13,113)],[(4,30),(10,30),(11,50),(15,27)],[(7,30),(8,77),(17,30)],[(12,30),(13,37),(14,70)]],by decide +kernel⟩

theorem slope830_2 :
    Pass ⟨8,3,0⟩ [1,1,1,5] 11 2 (fun _ => 274) (fun _ => 47) 0 := by
  exact ⟨[[(1,235),(2,587)],[(2,823),(3,1410),(6,581),(7,1172),(17,124)],[(4,235),(7,238),(8,470),(11,899),(12,387),(18,511)],[(5,47),(13,8),(14,634),(20,133)],[(6,124),(14,71),(15,470),(21,705)],[(9,47),(10,123),(11,511),(23,141)],[(10,582),(12,83),(24,705)],[(13,133),(26,141)],[(16,47),(17,581),(18,194)],[(18,705),(19,470),(22,195)],[(20,8),(22,266)],[(25,274)]],by decide +kernel⟩

end PermAllN.Wave93B

