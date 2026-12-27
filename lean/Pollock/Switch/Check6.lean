module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_1_8_32 (r : Regular ⟨1,2,32,0,0,0⟩) : Regular ⟨1,8,32,0,0,0⟩ := by
  apply transfer r
    ⟨1,2,⟨⟨-1,0,0⟩,⟨0,-2,0⟩,⟨0,0,1⟩⟩,
      [⟨⟨2,0,0⟩,⟨0,1,0⟩,⟨0,0,-2⟩⟩],
      4,[0,1],[0,1],[2]⟩
  decide +kernel

end Pollock.Switch
