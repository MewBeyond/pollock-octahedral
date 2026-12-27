module

public import Pollock.Switch.Binary
public import Pollock.Switch.Divide

/-! The two equal coefficients 16. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

theorem reg_1_16_16 : Regular (D 16 16) := by
  intro n hn h
  by_cases div : 4 ∣ n
  · obtain ⟨m,rfl⟩ := div
    have g : Local (D 4 4) m := divide_first (p:=2) (by decide) (by decide) h
    obtain ⟨s,e⟩ := reg_1_4_4 _ (show 0 < m by omega) g
    change (D 4 4).q s = m at e
    rw [valD] at e
    exact repD (2*s.a) s.b s.c (by linarith)
  have r : n%8=1 := by
    obtain ⟨a,b,c,f⟩ := shape h (p:=2) (by decide) 3
    have := sq8 a
    omega
  by_cases ns : IsSquare n
  · exact squareD ns 16 16
  have e := via (b:=1) (c:=1) reg_1_1_1
    ⟨⟨1,0,0⟩,⟨0,4,0⟩,⟨0,0,4⟩⟩ (A:=D 16 16) (by decide) hn h
  obtain ⟨x,y,z,f,⟨a,rfl⟩,b,rfl⟩ := (both r ns e).1
  exact repD x a b (by linarith)

end Pollock.Switch
