module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_1_8_64 (w : One ⟨1,8,64,0,0,0⟩) : Regular ⟨1,8,64,0,0,0⟩ := by
  apply transfer_split reg_1_1_1 w
    ⟨2,16,⟨⟨-1,-1,0⟩,⟨0,0,4⟩,⟨-8,8,0⟩⟩,
      [⟨⟨8,0,-1⟩,⟨8,0,1⟩,⟨0,4,0⟩⟩,
       ⟨⟨8,0,-1⟩,⟨0,4,0⟩,⟨8,0,1⟩⟩,
       ⟨⟨0,4,0⟩,⟨8,0,-1⟩,⟨8,0,1⟩⟩,
       ⟨⟨8,0,-1⟩,⟨0,4,0⟩,⟨-8,0,-1⟩⟩,
       ⟨⟨8,0,-1⟩,⟨-8,0,-1⟩,⟨0,4,0⟩⟩,
       ⟨⟨0,4,0⟩,⟨8,0,-1⟩,⟨-8,0,-1⟩⟩],
      128,[0,1,4,9,16,17,25,33,36,41,49,57,64,65,68,73,81,89,97,100,105,113,121],[0,2,8,16,18,24,32,34,48,50,64,66,72,82,88,96,98,114],[1,4,8]⟩
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, ?_⟩
  · refine ⟨rfl,rfl,rfl,by decide,by decide,by decide +kernel,?_⟩
    repeat
      rw [List.forall_mem_cons]
      constructor
      · decide +kernel
    decide +kernel
  · intro x
    change Fin 16 at x
    fin_cases x <;> decide +kernel

end Pollock.Switch
