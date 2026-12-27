module

public import Pollock.Switch.Divide

/-! A division at 5 and a two-square residue test. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

theorem reg_1_5_25 : Regular (D 5 25) := by
  intro n hn h
  by_cases div : 5 ∣ n
  · obtain ⟨m,rfl⟩ := div
    let M : Map3 := ⟨⟨0,1,0⟩,⟨5,0,0⟩,⟨0,0,5⟩⟩
    have inc : M.Check (D 5 5) (D 5 25) 1 5 := by decide +revert
    have d : Descent (D 5 25) M 5 5 := by
      intro s dv
      rw [valD] at dv
      have := sq5 s.a
      simp only [Map3.Hit,M,Map3.run,zero_mul,one_mul,add_zero,zero_add]
      omega
    have g := descend (by decide) inc d h m (by ring)
    obtain ⟨s,e⟩ := reg_1_5_5 _ (show 0 < m by omega) g
    change (D 5 5).q s = m at e
    rw [valD] at e
    exact repD (5*s.b) s.a s.c (by linarith)
  have r : n%5=1 ∨ n%5=4 := by
    obtain ⟨a,b,c,f⟩ := shape h (p:=5) (by decide) 1
    have := sq5 a
    omega
  obtain ⟨x,y,z,e⟩ := via (b:=1) (c:=5) reg_1_1_5
    ⟨⟨1,0,0⟩,⟨0,0,1⟩,⟨0,5,0⟩⟩ (A:=D 5 25) (by decide) hn h
  have a := sq5 x
  have b := sq5 y
  rcases (show 5 ∣ x ∨ 5 ∣ y by omega) with ⟨w,rfl⟩|⟨w,rfl⟩
  · exact repD y z w (by linarith)
  exact repD x z w (by linarith)

end Pollock.Switch
