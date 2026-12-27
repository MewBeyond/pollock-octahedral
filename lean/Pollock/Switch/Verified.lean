module

public import Pollock.Switch.Check1
public import Pollock.Switch.Check2
public import Pollock.Switch.Check3
public import Pollock.Switch.Check4
public import Pollock.Switch.Ones
public import Pollock.Switch.Five
public import Pollock.Switch.FortyEight
public import Pollock.Switch.Infinite
public import Pollock.Switch.Sixteen

/-! The remaining fourteen forms, with no regularity premise. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram Companion

def extra : List Triple :=
  [⟨1,1,16⟩,⟨1,2,32⟩,⟨1,3,36⟩,⟨1,4,16⟩,⟨1,4,36⟩,⟨1,8,32⟩,⟨1,8,64⟩,
   ⟨1,16,16⟩,⟨1,48,144⟩,⟨1,6,16⟩,⟨1,16,24⟩,⟨2,3,48⟩,⟨3,8,48⟩,⟨1,5,25⟩]

theorem complete : extra.length = 14 ∧ Companion.forms ⊆ Gram.selected ++ extra := by decide +kernel

theorem additional : ∀ g ∈ extra, Companion.Regular g := by
  simp only [extra,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨diagonal proved_1_1_16,diagonal proved_1_2_32,diagonal reg_1_3_36,
    diagonal proved_1_4_16,diagonal reg_1_4_36,diagonal proved_1_8_32,
    diagonal proved_1_8_64,diagonal reg_1_16_16,diagonal reg_1_48_144,
    diagonal reg_1_6_16,diagonal reg_1_16_24,diagonal reg_2_3_48,
    diagonal reg_3_8_48,diagonal reg_1_5_25⟩

theorem jonesPall : Companion.JonesPall := by
  intro g hg
  rcases List.mem_append.mp (complete.2 hg) with h|h
  · exact Gram.verified g h
  exact additional g h

end Pollock.Switch
