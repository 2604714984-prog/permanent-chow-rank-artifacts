module
public import PermAllN.Wave93B.Transport

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem slope900_1 :
    Pass ⟨9,0,0⟩ [1,8] 11 1 (fun _ => 137) (fun _ => 10) 0 := by
  exact ⟨[[(1,70),(2,194),(4,10)],[(1,10),(2,366),(3,560),(5,160)],[(6,137)]],by decide +kernel⟩

theorem slope900_2 :
    Pass ⟨9,0,0⟩ [1,8] 11 2 (fun _ => 274) (fun _ => 47) 0 := by
  exact ⟨[[(2,274)],[(2,1042),(3,3342)],[(3,1922),(4,3290),(7,2460)],[(6,376),(7,172)],[(8,2192)]],by decide +kernel⟩

end PermAllN.Wave93B

