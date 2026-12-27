module

public import Pollock.Sharp.Products

/-! The finite contribution to the improved logarithmic estimate.
    Each discarded good-prime allowance is subtracted exactly once. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp

open Finset

def quota (f : ℕ → ℕ → ℚ) (p : ℕ) : ℝ := (charges f p:ℝ)/mark

theorem exc_sub (A : ℕ) : removed A ⊆ oddPrimes := by
  intro p h
  obtain ⟨hp,pr,hs⟩ := Chandee.four_primes h
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,pr⟩

theorem good_total : ∑ p ∈ oddPrimes, quota good p ≤ 6.85 := by
  have h : oddPrimes ⊆ primesOdd := by
    intro p hp
    obtain ⟨a,b,c⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,Chandee.picked b c⟩
  have he := (sum_le_sum_of_subset_of_nonneg h
    (f := charges good) (by intros; omega)).trans grid.1
  have e := Nat.cast_le (α := ℝ) |>.mpr he
  rw [Nat.cast_sum] at e
  unfold quota mark
  rw [← sum_div]
  push_cast at e ⊢
  linarith

theorem correction (A : ℕ) :
    (∑ p ∈ removed A, (quota bad p - quota good p)) ≤
      weighted A (-0.04) 0.28 0.68 0.75 := by
  rw [Chandee.four_sum]
  obtain ⟨_,g₁,g₂,g₃,g₄,b₁,b₂,b₃,b₄,_⟩ := grid
  have e₁ := Nat.cast_le (α := ℝ) |>.mpr g₁
  have e₂ := Nat.cast_le (α := ℝ) |>.mpr g₂
  have e₃ := Nat.cast_le (α := ℝ) |>.mpr g₃
  have e₄ := Nat.cast_le (α := ℝ) |>.mpr g₄
  have f₁ := Nat.cast_le (α := ℝ) |>.mpr b₁
  have f₂ := Nat.cast_le (α := ℝ) |>.mpr b₂
  have f₃ := Nat.cast_le (α := ℝ) |>.mpr b₃
  have f₄ := Nat.cast_le (α := ℝ) |>.mpr b₄
  unfold quota mark
  push_cast at *
  apply weighted_mono <;> linarith

theorem restrict_sum (A : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ oddPrimes, if p ∈ removed A then f p else 0) = ∑ p ∈ removed A, f p := by
  rw [← sum_filter,show oddPrimes.filter (fun p => p ∈ removed A) = removed A from ?_]
  ext p
  simp only [mem_filter]
  exact and_iff_right_of_imp (fun h => exc_sub A h)

theorem Roots.total_bound {A D q : ℕ} {B : Chandee.LocalData A D q}
    {τ : DyadicType} {adj χ : ℕ → ℝ} (K : Kernels) (h : Roots B τ adj χ) :
    polynomial K B adj χ + Chandee.badLog B ≤
      0.56 + 6.85 + weighted A (-0.04) 0.28 0.68 0.75 := by
  have s : ∀ p ∈ oddPrimes, powers (power K B adj χ) p +
      (if p ∈ removed A then Real.log (B.b p) else 0) ≤
      quota good p + (if p ∈ removed A then quota bad p - quota good p else 0) := by
    intro p hp
    by_cases t : p ∈ removed A
    · rw [ite_eq_left t,ite_eq_left t,add_sub_cancel]
      exact h.bad_bound K t
    · rw [ite_eq_right t,ite_eq_right t,add_zero,add_zero]
      obtain ⟨_,a,b⟩ := mem_filter.mp hp
      exact h.good_bound K a b
  have u := sum_le_sum s
  rw [sum_add_distrib,sum_add_distrib,restrict_sum A,restrict_sum A] at u
  unfold polynomial Chandee.badLog
  linarith only [u,h.dyadic K,correction A,good_total]

end Pollock.Sharp
