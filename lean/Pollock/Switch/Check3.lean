module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! An additional transfer with its full list of matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch

open Gram

set_option maxHeartbeats 18000000 in
theorem reg_2_3_48 : Regular ⟨2,3,48,0,0,0⟩ := by
  apply transfer reg_1_6_24
    ⟨2,16,⟨⟨-2,0,0⟩,⟨0,-1,0⟩,⟨0,0,2⟩⟩,
      [⟨⟨8,0,0⟩,⟨0,16,0⟩,⟨0,0,-8⟩⟩,
       ⟨⟨8,0,0⟩,⟨0,0,-4⟩,⟨0,32,0⟩⟩,
       ⟨⟨4,4,-1⟩,⟨12,4,3⟩,⟨24,-24,-2⟩⟩,
       ⟨⟨4,4,-1⟩,⟨12,4,3⟩,⟨-24,24,2⟩⟩,
       ⟨⟨4,4,-1⟩,⟨-12,12,1⟩,⟨24,8,6⟩⟩,
       ⟨⟨4,4,-1⟩,⟨-12,12,1⟩,⟨-24,-8,-6⟩⟩],
      128,[0,1,4,9,16,17,25,33,36,41,49,57,64,65,68,73,81,89,97,100,105,113,121],[0,4,6,8,10,16,22,24,26,28,32,36,38,40,42,54,56,58,60,64,68,70,72,74,80,86,88,90,92,96,100,102,104,106,112,118,120,122,124],[1,2,8]⟩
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
