module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_1_2_32 (w : One ⟨1,2,32,0,0,0⟩) : Regular ⟨1,2,32,0,0,0⟩ := by
  apply transfer_split reg_1_1_1 w
    ⟨1,8,⟨⟨-1,0,0⟩,⟨0,-1,1⟩,⟨0,-4,-4⟩⟩,
      [⟨⟨8,0,0⟩,⟨0,4,-1⟩,⟨0,4,1⟩⟩,
       ⟨⟨8,0,0⟩,⟨0,4,-1⟩,⟨0,-4,-1⟩⟩,
       ⟨⟨0,4,-1⟩,⟨8,0,0⟩,⟨0,4,1⟩⟩,
       ⟨⟨0,4,-1⟩,⟨0,4,1⟩,⟨8,0,0⟩⟩,
       ⟨⟨0,4,-1⟩,⟨8,0,0⟩,⟨0,-4,-1⟩⟩,
       ⟨⟨0,4,-1⟩,⟨0,-4,-1⟩,⟨8,0,0⟩⟩],
      32,[0,1,4,9,16,17,25],[0,1,2,3,4,6,8,9,11,12,16,17,18,19,22,24,25,27],[1,2,4]⟩
  decide +kernel

end Pollock.Switch
