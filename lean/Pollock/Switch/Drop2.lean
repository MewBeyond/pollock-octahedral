module

public import Pollock.Switch.Small

/-! Exhaustive reduction at L = 2. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

set_option maxHeartbeats 5000000 in
theorem drop_2_2 : Drop 2 2 := by
  apply drop_of_test (by decide)
    [⟨-1,-1,0,0⟩,
     ⟨0,0,-1,0⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_2_3 : Drop 2 3 := by
  apply drop_of_test (by decide)
    [⟨-1,0,-1,0⟩,
     ⟨-1,0,0,-1⟩,
     ⟨-1,0,0,1⟩,
     ⟨-1,0,1,0⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_2_4 : Drop 2 4 := by
  apply drop_of_test (by decide)
    [⟨-2,0,0,0⟩,
     ⟨-1,-1,-1,0⟩,
     ⟨-1,-1,0,-1⟩,
     ⟨-1,-1,0,1⟩,
     ⟨-1,-1,1,0⟩,
     ⟨0,0,-1,-1⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_2_5 : Drop 2 5 := by
  apply drop_of_test (by decide)
    [⟨-2,-1,0,0⟩,
     ⟨-2,1,0,0⟩,
     ⟨-1,0,-1,-1⟩,
     ⟨-1,0,-1,1⟩,
     ⟨-1,0,1,-1⟩,
     ⟨-1,0,1,1⟩]
  decide +kernel

end Pollock.Switch
