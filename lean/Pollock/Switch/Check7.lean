module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_1_1_16 (w : One ⟨1,1,16,0,0,0⟩) : Regular ⟨1,1,16,0,0,0⟩ := by
  apply transfer_split reg_1_1_1 w
    ⟨1,4,⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,4⟩⟩,
      [⟨⟨4,0,0⟩,⟨0,4,0⟩,⟨0,0,-1⟩⟩,
       ⟨⟨4,0,0⟩,⟨0,0,-1⟩,⟨0,4,0⟩⟩,
       ⟨⟨0,0,-1⟩,⟨4,0,0⟩,⟨0,4,0⟩⟩],
      16,[0,1,4,9],[0,1,2,4,5,8,9,10,13],[1,2,4]⟩
  decide +kernel

end Pollock.Switch
