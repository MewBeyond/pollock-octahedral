module

public import Pollock.Spinor
public import Mathlib.NumberTheory.SumFourSquares

/-! Producing the rational factor in the spinor norm calculation. -/
@[expose] public section
noncomputable section
namespace Pollock
open _root_.Pollock.Lattice

theorem rational_norm {r : ℚ} (hr : 0 < r) :
    ∃ (a : ℚ) (w : V ℚ), nrd a w = r := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (r.num.natAbs * r.den)
  have hq : (a:ℚ)^2 + (b:ℚ)^2 + (c:ℚ)^2 + (d:ℚ)^2 = (r.num:ℚ)*r.den := by
    have e := congrArg (fun n : ℕ => (n:ℚ)) h
    push_cast at e
    rw [← Int.cast_natCast r.num.natAbs,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr.le)] at e
    exact e
  have hd : (r.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  refine ⟨a/r.den,⟨b/r.den,c/r.den,d/r.den⟩,?_⟩
  apply Eq.trans _ (Rat.num_div_den r)
  simp only [nrd,sqn]
  field_simp
  linarith only [hq]

local instance rationalPrimeFact (p : Nat.Primes) : Fact (p:ℕ).Prime := ⟨p.property⟩

theorem spinor_factorization (v : (p : Nat.Primes) → ℚ_[(p:ℕ)])
    (nonzero : ∀ p, v p ≠ 0) (S : Finset Nat.Primes)
    (finite : ∀ p, p ∉ S → (v p).valuation = 0) :
    ∃ (a : ℚ) (w : V ℚ), 0 < nrd a w ∧
      ∀ p : Nat.Primes, inLocalNorm p (v p / (nrd a w:ℚ)) := by
  obtain ⟨r,hr,h⟩ := spinorTrivial v nonzero S finite
  obtain ⟨a,w,e⟩ := rational_norm hr
  exact ⟨a,w,by rw [e];exact hr,by rw [e];exact h⟩

end Pollock
