module

public import Pollock.Gram.Diagonal
public import Pollock.Companion.Forms
public import Pollock.Gram.Routes01
public import Pollock.Gram.Routes02
public import Pollock.Gram.Routes03
public import Pollock.Gram.Routes04
public import Pollock.Gram.Routes05
public import Pollock.Gram.Routes06
public import Pollock.Gram.Routes07
public import Pollock.Gram.Routes08
public import Pollock.Gram.Routes09

/-! The 81 diagonal forms used in the reduced search. All regularity proofs are internal. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
open Pollock.Companion

def selected : List Triple :=
  [⟨1,1,1⟩,⟨1,1,2⟩,⟨1,1,3⟩,⟨1,1,4⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,1,8⟩,
    ⟨1,1,9⟩,⟨1,1,12⟩,⟨1,1,24⟩,⟨1,2,2⟩,⟨1,2,3⟩,⟨1,2,4⟩,⟨1,2,5⟩,
    ⟨1,2,6⟩,⟨1,2,8⟩,⟨1,2,10⟩,⟨1,2,16⟩,⟨1,3,3⟩,⟨1,3,4⟩,⟨1,3,6⟩,
    ⟨1,3,9⟩,⟨1,3,10⟩,⟨1,3,12⟩,⟨1,3,18⟩,⟨1,3,30⟩,⟨1,4,4⟩,⟨1,4,6⟩,
    ⟨1,4,8⟩,⟨1,4,12⟩,⟨1,4,24⟩,⟨1,5,5⟩,⟨1,5,8⟩,⟨1,5,10⟩,⟨1,5,40⟩,
    ⟨1,6,6⟩,⟨1,6,9⟩,⟨1,6,18⟩,⟨1,6,24⟩,⟨1,8,8⟩,⟨1,8,16⟩,⟨1,8,24⟩,
    ⟨1,8,40⟩,⟨1,9,9⟩,⟨1,9,12⟩,⟨1,9,24⟩,⟨1,10,30⟩,⟨1,12,12⟩,⟨1,16,48⟩,
    ⟨1,24,24⟩,⟨1,24,72⟩,⟨1,40,120⟩,⟨2,2,3⟩,⟨2,3,3⟩,⟨2,3,6⟩,⟨2,3,8⟩,
    ⟨2,3,9⟩,⟨2,3,12⟩,⟨2,3,18⟩,⟨2,5,6⟩,⟨2,5,10⟩,⟨2,5,15⟩,⟨2,6,9⟩,
    ⟨2,6,15⟩,⟨3,3,4⟩,⟨3,3,8⟩,⟨3,4,4⟩,⟨3,4,12⟩,⟨3,4,36⟩,⟨3,8,8⟩,
    ⟨3,8,12⟩,⟨3,8,24⟩,⟨3,8,72⟩,⟨3,10,30⟩,⟨3,16,48⟩,⟨3,40,120⟩,⟨5,6,15⟩,
    ⟨5,8,24⟩,⟨5,8,40⟩,⟨8,9,24⟩,⟨8,15,24⟩]

theorem selected_count : selected.length = 81 ∧ selected.Nodup ∧ selected ⊆ forms := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem verified : ∀ g ∈ selected, Companion.Regular g := by
  simp only [selected,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨diagonal reg_1_1_1,diagonal reg_1_1_2,diagonal reg_1_1_3,diagonal reg_1_1_4,
    diagonal reg_1_1_5,diagonal reg_1_1_6,diagonal reg_1_1_8,diagonal reg_1_1_9,
    diagonal reg_1_1_12,diagonal reg_1_1_24,diagonal reg_1_2_2,diagonal reg_1_2_3,
    diagonal reg_1_2_4,diagonal reg_1_2_5,diagonal reg_1_2_6,diagonal reg_1_2_8,
    diagonal reg_1_2_10,diagonal reg_1_2_16,diagonal reg_1_3_3,diagonal reg_1_3_4,
    diagonal reg_1_3_6,diagonal reg_1_3_9,diagonal reg_1_3_10,diagonal reg_1_3_12,
    diagonal reg_1_3_18,diagonal reg_1_3_30,diagonal reg_1_4_4,diagonal reg_1_4_6,
    diagonal reg_1_4_8,diagonal reg_1_4_12,diagonal reg_1_4_24,diagonal reg_1_5_5,
    diagonal reg_1_5_8,diagonal reg_1_5_10,diagonal reg_1_5_40,diagonal reg_1_6_6,
    diagonal reg_1_6_9,diagonal reg_1_6_18,diagonal reg_1_6_24,diagonal reg_1_8_8,
    diagonal reg_1_8_16,diagonal reg_1_8_24,diagonal reg_1_8_40,diagonal reg_1_9_9,
    diagonal reg_1_9_12,diagonal reg_1_9_24,diagonal reg_1_10_30,diagonal reg_1_12_12,
    diagonal reg_1_16_48,diagonal reg_1_24_24,diagonal reg_1_24_72,diagonal reg_1_40_120,
    diagonal reg_2_2_3,diagonal reg_2_3_3,diagonal reg_2_3_6,diagonal reg_2_3_8,
    diagonal reg_2_3_9,diagonal reg_2_3_12,diagonal reg_2_3_18,diagonal reg_2_5_6,
    diagonal reg_2_5_10,diagonal reg_2_5_15,diagonal reg_2_6_9,diagonal reg_2_6_15,
    diagonal reg_3_3_4,diagonal reg_3_3_8,diagonal reg_3_4_4,diagonal reg_3_4_12,
    diagonal reg_3_4_36,diagonal reg_3_8_8,diagonal reg_3_8_12,diagonal reg_3_8_24,
    diagonal reg_3_8_72,diagonal reg_3_10_30,diagonal reg_3_16_48,diagonal reg_3_40_120,
    diagonal reg_5_6_15,diagonal reg_5_8_24,diagonal reg_5_8_40,diagonal reg_8_9_24,
    diagonal reg_8_15_24⟩

theorem family : Companion.Family selected := by
  intro g hg
  exact ⟨supported g (selected_count.2.2 hg),verified g hg⟩

end Pollock.Gram
