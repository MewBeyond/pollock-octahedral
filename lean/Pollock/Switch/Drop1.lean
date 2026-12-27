module

public import Pollock.Switch.Small

/-! Exhaustive reduction at L = 1. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

set_option maxHeartbeats 5000000 in
theorem drop_1_2 : Drop 1 2 := by
  apply drop_of_test (by decide)
    [⟨-1,-1,0,0⟩,
     ⟨-1,0,-1,0⟩,
     ⟨-1,0,0,-1⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_1_3 : Drop 1 3 := by
  apply drop_of_test (by decide)
    [⟨-1,-1,-1,0⟩,
     ⟨-1,-1,0,-1⟩,
     ⟨-1,-1,0,1⟩,
     ⟨-1,-1,1,0⟩]
  decide +kernel

end Pollock.Switch
