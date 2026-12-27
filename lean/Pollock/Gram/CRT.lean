module

public import Pollock.Gram.Signs

/-! Simultaneous unit congruences for the auxiliary prime. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
theorem join_mod {m n : ℤ} (co : IsCoprime m n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  obtain ⟨a,b,t⟩ := co
  refine ⟨x*b*n + y*a*m,Int.modEq_iff_dvd.mpr ⟨(x-y)*a,?_⟩,
    Int.modEq_iff_dvd.mpr ⟨(y-x)*b,?_⟩⟩
  · linear_combination -x*t
  · linear_combination -y*t

theorem solve_mod {m t : ℤ} (co : IsCoprime t m) (a : ℤ) :
    ∃ x : ℤ, t*x ≡ a [ZMOD m] := by
  obtain ⟨r,s,h⟩ := co
  exact ⟨r*a,Int.modEq_iff_dvd.mpr ⟨s*a,by linear_combination -a*h⟩⟩

theorem unit_mod {m t a x : ℤ} (h : t*x ≡ a [ZMOD m]) (ha : IsCoprime a m) :
    IsCoprime x m := by
  obtain ⟨r,s,rs⟩ := ha
  obtain ⟨k,hk⟩ := h.dvd
  exact ⟨r*t,s+r*k,by linear_combination rs - r*hk⟩

variable {g h e k t a : ℕ}

theorem odd_cop {n : ℕ} (hn : Odd n) : Nat.Coprime n 8 :=
  (Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr hn)).symm

theorem OddPart.crt (u : OddPart g h e k)
    (tt : t=1 ∨ t=2) (ra : a=1 ∨ a=3 ∨ a=5) :
    ∃ x : ℤ, IsCoprime x ((k*h*8:ℕ):ℤ) ∧
      (t:ℤ)*x ≡ -(g:ℤ) [ZMOD (k:ℤ)] ∧
      (t:ℤ)*x ≡ 22*g [ZMOD (h:ℤ)] ∧
      x ≡ a [ZMOD 8] := by
  have ht {n : ℕ} (hn : Odd n) : IsCoprime (t:ℤ) n := by
    apply Nat.Coprime.isCoprime
    rcases tt with rfl|rfl
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr hn
  have oh := u.split.part.facts.2.2.2.1
  obtain ⟨x,X⟩ := solve_mod (ht u.odd) (-(g:ℤ))
  obtain ⟨y,Y⟩ := solve_mod (ht oh) (22*g)
  obtain ⟨z,U,V⟩ := join_mod u.cop.2.isCoprime x y
  obtain ⟨w,R,S⟩ := join_mod (odd_cop (u.odd.mul oh)).isCoprime z a
  rw [Nat.cast_mul] at R
  norm_num at S
  have α := (((R.of_dvd (dvd_mul_right _ _)).trans U).mul_left (t:ℤ)).trans X
  have β := (((R.of_dvd (dvd_mul_left _ _)).trans V).mul_left (t:ℤ)).trans Y
  refine ⟨w,?_,α,β,S⟩
  push_cast
  refine ((unit_mod α u.cop.1.symm.isCoprime.neg_left).mul_right (unit_mod β ?_)).mul_right ?_
  · simpa using u.split.part.facts.2.2.2.2.2.1.isCoprime
  · apply unit_mod (t:=1) (a:=(a:ℤ)) (by rw [one_mul];exact S)
    rcases ra with rfl|rfl|rfl <;> rw [Int.isCoprime_iff_gcd_eq_one] <;> decide

end Pollock.Gram
