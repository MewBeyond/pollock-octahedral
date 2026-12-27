module

public import Pollock.Switch.Binary
public import Pollock.Switch.Check5
public import Pollock.Switch.Check6
public import Pollock.Switch.Check7
public import Pollock.Switch.Check8
public import Pollock.Switch.Check9

/-! The branches at 1 modulo 8 and their two descendants. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

theorem one_1_1_16 : One (D 1 16) := by
  intro n hn r a
  by_cases s : IsSquare n
  · exact squareD s 1 16
  have e := via (b:=1) (c:=1) reg_1_1_1
    ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,4⟩⟩ (A:=D 1 16) (by decide) hn a
  obtain ⟨x,y,z,h,_,u,rfl⟩ := (both r s e).1
  exact repD x y u (by linarith)

theorem one_1_2_32 : One (D 2 32) := by
  intro n hn r a
  by_cases s : IsSquare n
  · exact squareD s 2 32
  have e := via (b:=1) (c:=1) reg_1_1_1
    ⟨⟨1,0,0⟩,⟨0,1,1⟩,⟨0,4,-4⟩⟩ (A:=D 2 32) (by decide) hn a
  obtain ⟨x,y,z,h,hy,hz⟩ := (both r s e).2
  have ex : ∃ w : ℤ, w^2=z^2 ∧ 8 ∣ y-w := by
    by_cases b : 8 ∣ y-z
    · exact ⟨z,rfl,b⟩
    exact ⟨-z,by ring,by omega⟩
  obtain ⟨w,hw,k,hk⟩ := ex
  obtain ⟨t,ht⟩ := (show 2 ∣ y+w by omega)
  rw [← hw,show y=t+4*k by omega,show w=t-4*k by omega] at h
  exact repD x t k (by linarith)

theorem one_1_8_64 : One (D 8 64) := by
  intro n hn r a
  by_cases s : IsSquare n
  · exact squareD s 8 64
  have e := via (b:=1) (c:=2) reg_1_1_2
    ⟨⟨1,0,0⟩,⟨0,0,2⟩,⟨0,8,0⟩⟩ (A:=D 8 64) (by decide) hn a
  obtain ⟨x,y,z,h,⟨i,rfl⟩,j,rfl⟩ := doubled r s e
  exact repD x j i (by linarith)

theorem proved_1_1_16 : Regular (D 1 16) := reg_1_1_16 one_1_1_16
theorem proved_1_2_32 : Regular (D 2 32) := reg_1_2_32 one_1_2_32
theorem proved_1_8_64 : Regular (D 8 64) := reg_1_8_64 one_1_8_64
theorem proved_1_4_16 : Regular (D 4 16) := reg_1_4_16 proved_1_1_16
theorem proved_1_8_32 : Regular (D 8 32) := reg_1_8_32 proved_1_2_32

end Pollock.Switch
