module

public import Pollock.Switch.Toggle
public import Pollock.Switch.Scalar

/-! A half turn of the binary form and the switch modulo 3. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram
variable {x z : ℤ}

theorem half (hx : x%2=1) (hz : z%2=1) :
    ∃ u v : ℤ, x=u+3*v ∧ x^2+3*z^2=(2*u)^2+3*(2*v)^2 := by
  have ex : ∃ w : ℤ, w^2=z^2 ∧ 4 ∣ x-w := by
    by_cases d : 4 ∣ x-z
    · exact ⟨z,rfl,d⟩
    exact ⟨-z,by ring,by omega⟩
  obtain ⟨w,e,t,h⟩ := ex
  refine ⟨w+t,t,by omega,?_⟩
  rw [← e,show x=w+4*t by omega]
  ring

theorem reg_1_3_36 : Regular (D 3 36) := by
  intro n hn h
  have r : n%3=0 ∨ n%3=1 := by
    obtain ⟨a,b,c,f⟩ := shape h (p:=3) (by decide) 1
    have := sq3 a
    omega
  obtain ⟨x,z,w,e⟩ := via (b:=3) (c:=4) reg_1_3_4
    ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,3⟩⟩ (A:=D 3 36) (by decide) hn h
  by_cases d : 3 ∣ w
  · obtain ⟨i,rfl⟩ := d
    exact repD x z i (by linarith)
  have a := sq3 x
  have b := sq3 w
  have xx : 3 ∣ x := by omega
  have n3 : n%3=1 := by omega
  by_cases f : 2 ∣ x
  · obtain ⟨i,hi⟩ := (show 6 ∣ x by omega)
    exact repD (2*w) z i (by rw [hi] at e;linarith)
  by_cases g : z%2=1
  · obtain ⟨u,v,s,k⟩ := half (by omega : x%2=1) g
    obtain ⟨i,hi⟩ := (show 3 ∣ u by omega)
    rw [hi] at k
    exact repD (2*w) (2*v) i (by linarith)
  by_cases ns : IsSquare n
  · exact squareD ns 3 36
  have n4 : n%4=1 := by have c := sq8 x;have l := sq8 z;omega
  have t : x^2+(2*w)^2+3*z^2=n := by linarith
  obtain ⟨u,hu⟩ := take_turn t (Or.inr ⟨rfl,n4,n3⟩) ns (by omega)
  obtain ⟨k,hk⟩ := u.six (by unfold Target at hu;omega) xx (dvd_mul_right 2 w)
  have y := u.rep
  rw [hk] at y
  exact repD u.i u.k k (by linarith)

theorem reg_1_12_36 : Regular (D 12 36) := by
  intro n hn h
  obtain ⟨x,z,w,e⟩ := via reg_1_3_36
    ⟨⟨1,0,0⟩,⟨0,2,0⟩,⟨0,0,1⟩⟩ (A:=D 12 36) (by decide) hn h
  by_cases d : 2 ∣ z
  · obtain ⟨i,rfl⟩ := d
    exact repD x i w (by linarith)
  have hx : x%2=1 := by
    obtain ⟨a,b,c,f⟩ := shape h (p:=2) (by decide) 2
    have aa := sq8 a
    have xx := sq8 x
    have zz := sq8 z
    omega
  obtain ⟨u,v,_,k⟩ := half hx (show z%2=1 by omega)
  exact repD (2*u) v w (by linarith)

end Pollock.Switch
