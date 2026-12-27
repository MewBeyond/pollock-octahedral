module

public import Pollock.Table.Axes
public import Pollock.Switch.Scalar

/-! The six entries of Table I containing the prime 7. -/
@[expose] public section
noncomputable section
namespace Pollock.Table
open Gram

theorem reg_1_21_21 : Holds ⟨1,21,21,0,0,0⟩ := by
  intro n hn loc
  obtain ⟨x,y,z,h⟩ := axes (k:=21) (c:=1) (by decide) (by decide)
    ⟨⟨0,0,1⟩,⟨21,0,0⟩,⟨0,21,0⟩⟩ (by decide) hn loc
  exact ⟨⟨z,x,y⟩,by simp [G.q] at h ⊢;linarith⟩

theorem reg_3_3_7 : Holds ⟨3,3,7,0,0,0⟩ := by
  intro n hn loc
  obtain ⟨x,y,z,h⟩ := axes (k:=3) (c:=7) (by decide) (by decide)
    ⟨⟨3,0,0⟩,⟨0,3,0⟩,⟨0,0,1⟩⟩ (by decide) hn loc
  exact ⟨⟨x,y,z⟩,by simpa [G.q] using h⟩

theorem reg_3_7_7 : Holds ⟨3,7,7,0,0,0⟩ := by
  intro n hn loc
  obtain ⟨x,y,z,h⟩ := axes (k:=7) (c:=3) (by decide) (by decide)
    ⟨⟨0,0,1⟩,⟨7,0,0⟩,⟨0,7,0⟩⟩ (by decide) hn loc
  exact ⟨⟨z,x,y⟩,by simp [G.q];linarith⟩

theorem restrict {n k c : ℤ} (hk : k%3=1) (hc : 3 ∣ c) (r : n%3 ≠ 2)
    (rep : ∃ x y z : ℤ, k*x^2+k*y^2+c*z^2 = n) :
    ∃ x y z : ℤ, k*x^2+(9*k)*y^2+c*z^2 = n := by
  obtain ⟨x,y,z,e⟩ := rep
  have ec := hc.mul_right (z^2)
  have f (w : ℤ) : k*w^2 ≡ w^2 [ZMOD 3] := by
    simpa using (show k ≡ 1 [ZMOD 3] from hk).mul_right (w^2)
  have a := f x
  have b := f y
  unfold Int.ModEq at a b
  have i := Switch.sq3 x
  have j := Switch.sq3 y
  rcases (by omega : 3 ∣ x ∨ 3 ∣ y) with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact ⟨y,u,z,by linarith⟩
  · exact ⟨x,u,z,by linarith⟩

theorem reg_1_9_21 : Holds ⟨1,9,21,0,0,0⟩ := by
  intro n hn loc
  have r : n%3 ≠ 2 := by
    obtain ⟨s,t⟩ := loc 3 (by decide) 1
    simp [G.q,Int.ModEq] at t
    have := Switch.sq3 s.a
    omega
  have e := axes (k:=1) (c:=21) (by decide) (by decide)
    ⟨⟨1,0,0⟩,⟨0,3,0⟩,⟨0,0,1⟩⟩ (by decide) hn loc
  obtain ⟨x,y,z,h⟩ := restrict (by decide) (by decide) r e
  exact ⟨⟨x,y,z⟩,by simpa [G.q] using h⟩

theorem reg_3_7_63 : Holds ⟨3,7,63,0,0,0⟩ := by
  intro n hn loc
  have r : n%3 ≠ 2 := by
    obtain ⟨s,t⟩ := loc 3 (by decide) 1
    simp [G.q,Int.ModEq] at t
    have := Switch.sq3 s.b
    omega
  have e := axes (k:=7) (c:=3) (by decide) (by decide)
    ⟨⟨0,0,1⟩,⟨7,0,0⟩,⟨0,21,0⟩⟩ (by decide) hn loc
  obtain ⟨x,y,z,h⟩ := restrict (by decide) (by decide) r e
  exact ⟨⟨z,x,y⟩,by simp [G.q];linarith⟩

end Pollock.Table
