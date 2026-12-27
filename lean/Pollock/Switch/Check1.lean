module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_1_6_16 : Regular ⟨1,6,16,0,0,0⟩ := by
  apply transfer reg_1_4_6
    ⟨1,16,⟨⟨-1,0,0⟩,⟨0,0,1⟩,⟨0,-2,0⟩⟩,
      [⟨⟨16,0,0⟩,⟨0,0,-8⟩,⟨0,16,0⟩⟩,
       ⟨⟨0,0,-4⟩,⟨32,0,0⟩,⟨0,16,0⟩⟩,
       ⟨⟨12,4,-1⟩,⟨8,-8,-6⟩,⟨24,-8,6⟩⟩,
       ⟨⟨12,4,-1⟩,⟨-8,8,6⟩,⟨24,-8,6⟩⟩,
       ⟨⟨12,4,-1⟩,⟨8,-8,-6⟩,⟨-24,8,-6⟩⟩,
       ⟨⟨12,4,-1⟩,⟨-8,8,6⟩,⟨-24,8,-6⟩⟩],
      64,[0,1,4,9,16,17,25,33,36,41,49,57],[0,1,4,6,7,9,10,12,15,16,17,20,22,23,24,25,26,28,31,32,33,36,38,39,40,41,42,44,47,48,49,52,54,55,56,57,58,60,63],[1,4]⟩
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
