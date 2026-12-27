module

public import Pollock.Switch.Toggle
public import Pollock.Switch.Scalar

/-! Orientation of a sum of three squares or of two squares and a doubled square. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
variable {n : ℤ}

theorem orient (r : n%8=1) (rep : ∃ a b c : ℤ, a^2+1*b^2+1*c^2=n) :
    ∃ x y z : ℤ, x^2+y^2+1*z^2=n ∧ Odd x ∧
      (y%4=0 ∧ z%4=0 ∨ y%4=2 ∧ z%4=2) := by
  obtain ⟨a,b,c,h⟩ := rep
  rw [one_mul,one_mul] at h
  have f := sq8 a
  have g := sq8 b
  have k := sq8 c
  by_cases i : a%2=1
  · exact ⟨a,b,c,by omega,Int.odd_iff.mpr i,by omega⟩
  by_cases j : b%2=1
  · exact ⟨b,a,c,by omega,Int.odd_iff.mpr j,by omega⟩
  exact ⟨c,b,a,by omega,Int.odd_iff.mpr (by omega),by omega⟩

theorem both (r : n%8=1) (ns : ¬ IsSquare n) (rep : ∃ a b c : ℤ, a^2+1*b^2+1*c^2=n) :
    (∃ x y z : ℤ, x^2+y^2+z^2=n ∧ 4 ∣ y ∧ 4 ∣ z) ∧
    (∃ x y z : ℤ, x^2+y^2+z^2=n ∧ y%4=2 ∧ z%4=2) := by
  obtain ⟨x,y,z,h,a,b⟩ := orient r rep
  have w := Int.odd_iff.mp a
  obtain ⟨t,ht⟩ := take_turn h (Or.inl ⟨Or.inl rfl,r⟩) ns (by omega)
  have p : t.p%8=7 := by unfold Target at ht;omega
  have j := t.second p (Or.inl rfl) a (by omega) (by omega)
  have k := t.third p a (by omega) (by omega)
  have e := t.rep
  rw [one_mul] at e h
  rcases b with b|b
  · exact ⟨⟨x,y,z,h,by omega⟩,⟨t.i,t.j,t.k,e,by omega⟩⟩
  exact ⟨⟨t.i,t.j,t.k,e,by omega⟩,⟨x,y,z,h,b⟩⟩

theorem doubled (r : n%8=1) (ns : ¬ IsSquare n) (rep : ∃ a b c : ℤ, a^2+1*b^2+2*c^2=n) :
    ∃ x y z : ℤ, x^2+y^2+2*z^2=n ∧ 8 ∣ y ∧ 2 ∣ z := by
  have ex : ∃ x y z : ℤ, x^2+y^2+2*z^2=n ∧ Odd x ∧ 4 ∣ y ∧ 2 ∣ z := by
    obtain ⟨a,b,c,h⟩ := rep
    rw [one_mul] at h
    have f := sq8 a
    have g := sq8 b
    have k := sq8 c
    by_cases i : a%2=1
    · exact ⟨a,b,c,h,Int.odd_iff.mpr i,by omega⟩
    exact ⟨b,a,c,by omega,Int.odd_iff.mpr (by omega),by omega⟩
  obtain ⟨x,y,z,h,a,b,c⟩ := ex
  by_cases e : 8 ∣ y
  · exact ⟨x,y,z,h,e,c⟩
  have w := Int.odd_iff.mp a
  obtain ⟨t,ht⟩ := take_turn h (Or.inl ⟨Or.inr rfl,r⟩) ns (by omega)
  have p : t.p%8=7 := by unfold Target at ht;omega
  have j := t.second p (Or.inr rfl) a (by omega) c
  exact ⟨t.i,t.j,t.k,t.rep,by omega,t.even_last ht.bounds.2.2 c⟩

end Pollock.Switch
