module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_3_8_48 : Regular ⟨3,8,48,0,0,0⟩ := by
  apply transfer reg_1_6_24
    ⟨2,16,⟨⟨0,-1,0⟩,⟨-4,0,0⟩,⟨0,0,2⟩⟩,
      [⟨⟨0,4,0⟩,⟨16,0,0⟩,⟨0,0,-8⟩⟩,
       ⟨⟨0,4,0⟩,⟨0,0,-4⟩,⟨32,0,0⟩⟩,
       ⟨⟨4,2,-1⟩,⟨12,-6,1⟩,⟨8,12,6⟩⟩,
       ⟨⟨4,2,-1⟩,⟨12,-6,1⟩,⟨-8,-12,-6⟩⟩,
       ⟨⟨4,2,-1⟩,⟨4,6,3⟩,⟨24,-12,2⟩⟩,
       ⟨⟨4,2,-1⟩,⟨4,6,3⟩,⟨-24,12,-2⟩⟩],
      128,[0,1,4,9,16,17,25,33,36,41,49,57,64,65,68,73,81,89,97,100,105,113,121],[0,6,8,16,22,24,32,38,40,54,56,64,70,72,80,86,88,96,102,104,112,118,120],[1,8]⟩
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
