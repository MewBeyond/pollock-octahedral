module

public import Pollock.Switch.Small

/-! Exhaustive reduction at L = 3. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

set_option maxHeartbeats 5000000 in
theorem drop_3_2 : Drop 3 2 := by
  apply drop_of_test (by decide)
    [⟨-1,-1,0,0⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_3_3 : Drop 3 3 := by
  apply drop_of_test (by decide)
    [⟨0,0,-1,0⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_3_4 : Drop 3 4 := by
  apply drop_of_test (by decide)
    [⟨-2,0,0,0⟩,
     ⟨-1,0,-1,0⟩,
     ⟨-1,0,0,-1⟩,
     ⟨-1,0,0,1⟩,
     ⟨-1,0,1,0⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_3_5 : Drop 3 5 := by
  apply drop_of_test (by decide)
    [⟨-2,-1,0,0⟩,
     ⟨-2,1,0,0⟩,
     ⟨-1,-1,-1,0⟩,
     ⟨-1,-1,0,-1⟩,
     ⟨-1,-1,0,1⟩,
     ⟨-1,-1,1,0⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_3_6 : Drop 3 6 := by
  apply drop_of_test (by decide)
    [⟨0,0,-1,-1⟩]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem drop_3_7 : Drop 3 7 := by
  apply drop_of_test (by decide)
    [⟨-2,0,-1,0⟩,
     ⟨-2,0,0,-1⟩,
     ⟨-2,0,0,1⟩,
     ⟨-2,0,1,0⟩,
     ⟨-1,0,-1,-1⟩,
     ⟨-1,0,-1,1⟩,
     ⟨-1,0,1,-1⟩,
     ⟨-1,0,1,1⟩]
  decide +kernel

end Pollock.Switch
