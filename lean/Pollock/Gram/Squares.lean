module

public import Pollock.Gram.Parameters

/-! The three-square criterion from the determinant-one case.
No covering result or analytic estimate enters this proof. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram

theorem unit_det {n : ℕ} (h : ¬4 ∣ n) (r : n%8 ≠ 7) :
    ∃ x y z : ℕ, x^2+y^2+z^2 = n := by
  have sp : Split 1 1 n := by
    refine ⟨by decide, by omega, by simp, h, fun _ => by simpa using r, ?_⟩
    intro p hp hd
    rcases hp with rfl|rfl|rfl <;> norm_num at hd
  obtain ⟨s,hs⟩ := sp.represent
  refine ⟨s.a.natAbs,s.b.natAbs,s.c.natAbs,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa [base,G.q] using hs

theorem reduce_four {n : ℕ} (h : ¬∃ a b : ℕ, n = 4^a*(8*b+7)) :
    ∃ x y z : ℕ, x^2+y^2+z^2 = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  by_cases zero : n=0
  · exact ⟨0,0,0,by simp [zero]⟩
  by_cases d : 4 ∣ n
  · obtain ⟨m,rfl⟩ := d
    have smaller : ¬∃ a b : ℕ, m = 4^a*(8*b+7) := by
      rintro ⟨a,b,t⟩
      exact h ⟨a+1,b,by rw [t,pow_succ',mul_assoc]⟩
    obtain ⟨x,y,z,s⟩ := ih m (by omega) smaller
    exact ⟨2*x,2*y,2*z,by rw [← s];ring⟩
  exact unit_det d (fun he => h ⟨0,n/8,by simp only [pow_zero,one_mul]; omega⟩)

theorem exclusion {n : ℤ} (h : Approx (base 1) 2 n)
    (a b : ℕ) : n ≠ 4^a*(8*b+7) := by
  obtain ⟨d,r⟩ := at_place (d:=1) (p:=2) (by decide) (by decide)
  induction a generalizing n with
  | zero =>
    intro eq
    have := r n h
    simp [Need] at this
    rw [pow_zero,one_mul] at eq
    omega
  | succ a ih =>
    intro eq
    rw [pow_succ',mul_assoc] at eq
    subst n
    exact ih (h.divide (by decide) d) rfl

/-- The Gauss--Legendre theorem, including zero. -/
theorem three_squares (n : ℕ) :
    (∃ x y z : ℕ, x^2+y^2+z^2 = n) ↔ ¬∃ a b : ℕ, n = 4^a*(8*b+7) := by
  refine ⟨?_, reduce_four⟩
  rintro ⟨x,y,z,e⟩ ⟨a,b,h⟩
  have rep : (base 1).q ⟨x,y,z⟩ = n := by
    simp [base,G.q]
    exact_mod_cast e
  have s : Approx (base 1) 2 n := fun _ => ⟨_,by rw [rep]⟩
  exact exclusion s a b (by exact_mod_cast h)

end Pollock.Gram
