module

public import Pollock.Euler.Axis
public import Pollock.Joint

/-! A direct estimate for the reciprocal of the primitive odd quadratic
    L-value. This argument needs only its own critical-line condition and
    partial fractions, and works at every discriminant in the family. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge
open Finset

variable {D A : ℕ} {F : ℂ → ℂ}

theorem absent (χ : DirichletCharacter ℂ D) (ha : A ∣ D)
    {p : ℕ} (hp : p ∈ removed A) : Dirichlet.coeff χ p = 0 := by
  have u : ¬ IsUnit (p : ZMod D) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,(Chandee.four_primes hp).2.1,dvd_refl _,dvd_trans (mem_filter.mp hp).2 ha⟩
  rw [Dirichlet.coeff,χ.map_nonunit u,Complex.zero_re]

theorem omissions [NeZero D] {χ : DirichletCharacter ℂ D}
    (ho : χ.Odd) (hq : χ.IsQuadratic) (hd : 2 ∣ D) (ha : A ∣ D)
    (T : Poisson.Spectrum .character (L D/2) χ.LFunction)
    (g : CriticalLine χ.LFunction) : Input χ.LFunction D 1 (deleted ∪ removed A) := by
  let E := Dirichlet.euler χ hq hd
  refine ⟨fromSpectrum T (Poisson.odd_regular ho) g,
    ⟨⟨E.c,E.rootLower,?_,E.logarithm,E.derivative⟩⟩⟩
  intro n hn
  rcases mem_union.mp hn with h|h
  · exact E.localZero n h
  exact absent χ ha h

theorem distinct (A : ℕ) : Disjoint deleted (removed A) := by
  rw [disjoint_left]
  intro n h t
  have e := (mem_filter.mp t).1
  fin_cases h <;> revert e <;> decide

theorem removed_cost (A : ℕ) :
    weighted A 0.336 0.199 0.073 0.049 ≤ ∑ n ∈ removed A, cost n := by
  have r := sum_le_sum (s := removed A)
    (fun _ hp => Chandee.cost_lower (mem_filter.mp hp).1)
  rw [Chandee.four_sum A Chandee.localCost] at r
  norm_num [Chandee.localCost] at r ⊢
  exact r

theorem direct (hd : 0 < D) (h : Input F D 1 (deleted ∪ removed A)) :
    -2*Real.log ‖F 1‖ ≤ 4.278 + 0.036*L D - 2*weighted A 0.336 0.199 0.073 0.049 := by
  obtain ⟨T,⟨E⟩⟩ := h
  have hl := euler_log E
  have hr := euler_deriv E
  rw [sum_union (distinct A)] at hl hr
  have e := edge_integral T (by norm_num)
  have k := mul_le_mul_of_nonneg_left hr J_nonneg
  have b := mul_le_mul_of_nonneg_left dyadic_gain.2 J_nonneg
  have s := removed_cost A
  unfold cost at s
  rw [sum_add_distrib,← mul_sum] at s
  push_cast at e
  linarith only [hl,dyadic_gain.1,s,k,b,J_bounds.2,e,
    mul_le_mul_of_nonneg_right J_bounds.2 (Lnonneg hd)]

end Pollock.Edge
