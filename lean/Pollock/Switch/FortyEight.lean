module

public import Pollock.Switch.Third
public import Pollock.Switch.Divide

/-! Lifting the (1,12,36) branch and rotating its odd complement. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

theorem reg_1_48_144 : Regular (D 48 144) := by
  intro n hn h
  by_cases div : 4 ∣ n
  · obtain ⟨m,rfl⟩ := div
    have g : Local (D 12 36) m := divide_first (p:=2) (by decide) (by decide) h
    obtain ⟨s,e⟩ := reg_1_12_36 m (by omega) g
    rw [valD] at e
    exact repD (2*s.a) s.b s.c (by linarith)
  have r : n%8=1 := by
    obtain ⟨a,b,c,f⟩ := shape h (p:=2) (by decide) 3
    have := sq8 a
    omega
  obtain ⟨x,z,w,e⟩ := via reg_1_3_36
    ⟨⟨1,0,0⟩,⟨0,4,0⟩,⟨0,0,2⟩⟩ (A:=D 48 144) (by decide) hn h
  have a := sq8 x
  have b := sq8 z
  obtain ⟨t,rfl⟩ := (show 2 ∣ z by omega)
  have g : x^2+12*t^2+36*w^2=n := by linarith
  have c := sq8 t
  have d := sq8 w
  by_cases j : 2 ∣ t
  · obtain ⟨u,hu⟩ := j
    obtain ⟨v,hv⟩ := (show 2 ∣ w by omega)
    rw [hu,hv] at g
    exact repD x u v (by linarith)
  obtain ⟨u,v,_,he⟩ := half (by omega : t%2=1) (by omega : w%2=1)
  exact repD x u v (by linarith)

end Pollock.Switch
