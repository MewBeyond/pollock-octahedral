module

public import Pollock.Gram.Routes01
public import Pollock.Gram.Routes08

/-! Regularity certificates, group 9. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram

set_option maxHeartbeats 6000000

theorem reg_2_6_9 : Regular ⟨2,6,9,0,0,0⟩ := by
  apply transfer reg_1_2_6
    ⟨1,9,⟨⟨0,-1,0⟩,⟨0,0,1⟩,⟨-3,0,0⟩⟩,
      [⟨⟨0,0,-3⟩,⟨9,0,0⟩,⟨0,9,0⟩⟩,
       ⟨⟨6,0,-1⟩,⟨3,0,4⟩,⟨0,9,0⟩⟩,
       ⟨⟨6,0,-1⟩,⟨-3,0,-4⟩,⟨0,9,0⟩⟩,
       ⟨⟨3,3,-1⟩,⟨6,-3,-2⟩,⟨9,0,6⟩⟩,
       ⟨⟨3,3,-1⟩,⟨-6,3,2⟩,⟨9,0,6⟩⟩,
       ⟨⟨3,3,-1⟩,⟨6,-3,-2⟩,⟨-9,0,-6⟩⟩,
       ⟨⟨3,3,-1⟩,⟨-6,3,2⟩,⟨-9,0,-6⟩⟩],
      9,[0,1,4,7],[0,2,5,6,8],[1]⟩
  decide +kernel

theorem reg_1_24_72 : Regular ⟨1,24,72,0,0,0⟩ := by
  apply transfer reg_1_6_18
    ⟨1,4,⟨⟨-1,0,0⟩,⟨0,-2,0⟩,⟨0,0,2⟩⟩,
      [⟨⟨4,0,0⟩,⟨0,2,0⟩,⟨0,0,-2⟩⟩,
       ⟨⟨4,0,0⟩,⟨0,1,-1⟩,⟨0,3,1⟩⟩,
       ⟨⟨4,0,0⟩,⟨0,1,-1⟩,⟨0,-3,-1⟩⟩],
      4,[0,1],[0,1],[1]⟩
  decide +kernel

theorem reg_8_9_24 : Regular ⟨8,9,24,0,0,0⟩ := by
  apply transfer reg_2_6_9
    ⟨1,4,⟨⟨-2,0,0⟩,⟨0,0,1⟩,⟨0,-2,0⟩⟩,
      [⟨⟨2,0,0⟩,⟨0,0,-2⟩,⟨0,4,0⟩⟩,
       ⟨⟨1,0,-1⟩,⟨3,0,1⟩,⟨0,4,0⟩⟩,
       ⟨⟨1,0,-1⟩,⟨-3,0,-1⟩,⟨0,4,0⟩⟩],
      4,[0,1],[0,1],[1]⟩
  decide +kernel

end Pollock.Gram
