module
public import PermAllN.Wave93B.Transport

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem cut1000_1 :
    Pass ⟨10,0,0⟩ [1,9] 11 1 (fun _ => 129) (fun _ => 10) 0 := by
  exact ⟨[[(2,129)],[(2,231),(3,840),(5,90)],[(6,129)]],by decide +kernel⟩

theorem cut1000_2 :
    Pass ⟨10,0,0⟩ [1,9] 11 2 (fun _ => 123) (fun _ => 23) 0 := by
  exact ⟨[[],[(3,1107)],[(3,825),(4,2898),(7,705)],[(7,123)],[(8,1107)]],by decide +kernel⟩

theorem cut1000_3 :
    Pass ⟨10,0,0⟩ [1,9] 11 3 (fun _ => 112) (fun _ => 43) 0 := by
  exact ⟨[[],[],[(4,4032)],[(4,1386),(5,5418),(9,2604)],[],[(9,1008)],[(10,4032)]],by decide +kernel⟩

theorem cut1000_4 :
    Pass ⟨10,0,0⟩ [1,9] 11 4 (fun _ => 56) (fun _ => 41) 0 := by
  exact ⟨[[],[],[],[(5,4704)],[(5,462),(6,3444),(11,3150)],[],[],[(11,2016)],[(12,4704)]],by decide +kernel⟩

end PermAllN.Wave93B

