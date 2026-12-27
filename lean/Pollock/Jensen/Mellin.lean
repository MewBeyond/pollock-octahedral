module

public import Pollock.Jensen.Entire

/-! Uniform strip bounds from two absolutely convergent Mellin integrals. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

open HurwitzZeta

def weight (P : WeakFEPair ℂ) (t : ℝ) :=
  ‖(t:ℂ)^((0:ℂ)-1) • P.f_modif t‖ + ‖(t:ℂ)^((2:ℂ)-1) • P.f_modif t‖

theorem integrable (P : WeakFEPair ℂ) :
    IntegrableOn (weight P) (Ioi 0) := by
  have v (s : ℂ) : MellinConvergent P.f_modif s :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent IntegrableOn at v
  exact (v 0).norm.add (v 2).norm

def bound (P : WeakFEPair ℂ) := ∫ t in Ioi 0, weight P t

theorem bound_nonneg (P : WeakFEPair ℂ) : 0 ≤ bound P :=
  integral_nonneg (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem vertical (P : WeakFEPair ℂ) (hz : 0 ≤ z.re) (hy : z.re ≤ 2) :
    ‖P.Λ₀ z‖ ≤ bound P := by
  refine norm_integral_le_of_norm_le (integrable P) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have ht : 0 < x := hx
  simp only [weight,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,
    show (2:ℂ).re = 2 by norm_num,Complex.zero_re,Complex.one_re]
  rcases le_total x 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_ge ht h (by linarith)) (norm_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le h (by linarith)) (norm_nonneg _)

theorem even_bound (a : UnitAddCircle) (hz : 0 ≤ z.re) (hy : z.re ≤ 3) :
    ‖completedHurwitzZetaEven₀ a z‖ ≤ bound (hurwitzEvenFEPair a) := by
  have v := vertical (hurwitzEvenFEPair a) (z := z/2)
    (by norm_num;linarith) (by norm_num;linarith)
  rw [completedHurwitzZetaEven₀,norm_div]
  norm_num
  linarith [bound_nonneg (hurwitzEvenFEPair a)]

theorem odd_bound (a : UnitAddCircle) (hz : 0 ≤ z.re) (hy : z.re ≤ 3) :
    ‖completedHurwitzZetaOdd a z‖ ≤ bound (hurwitzOddFEPair a) := by
  have v := vertical (hurwitzOddFEPair a) (z := (z+1)/2)
    (by norm_num;linarith) (by norm_num;linarith)
  rw [completedHurwitzZetaOdd,norm_div]
  simp only [WeakFEPair.Λ,hurwitzOddFEPair_f₀,hurwitzOddFEPair_g₀,smul_zero,sub_zero]
  norm_num
  linarith [bound_nonneg (hurwitzOddFEPair a)]

end Chi

end Pollock.Jensen
