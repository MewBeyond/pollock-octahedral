module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_1_16_24 : Regular ⟨1,16,24,0,0,0⟩ := by
  apply transfer reg_1_1_24
    ⟨1,16,⟨⟨-1,0,0⟩,⟨0,-4,0⟩,⟨0,0,1⟩⟩,
      [⟨⟨16,0,0⟩,⟨0,4,0⟩,⟨0,0,-16⟩⟩,
       ⟨⟨0,4,0⟩,⟨16,0,0⟩,⟨0,0,-16⟩⟩,
       ⟨⟨12,1,-2⟩,⟨4,3,2⟩,⟨48,-12,8⟩⟩,
       ⟨⟨12,1,-2⟩,⟨-4,-3,-2⟩,⟨48,-12,8⟩⟩,
       ⟨⟨12,1,-2⟩,⟨4,3,2⟩,⟨-48,12,-8⟩⟩,
       ⟨⟨12,1,-2⟩,⟨-4,-3,-2⟩,⟨-48,12,-8⟩⟩],
      64,[0,1,4,9,16,17,25,33,36,41,49,57],[0,1,4,9,12,16,17,20,24,25,28,32,33,36,40,41,44,48,49,52,56,57,60],[1,4]⟩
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
