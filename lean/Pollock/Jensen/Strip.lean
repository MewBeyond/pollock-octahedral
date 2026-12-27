module

public import Pollock.Jensen.Mellin
public import Pollock.Jensen.Bridge

/-! The entire completion has polynomial growth on the transition strip. The polar corrections vanish off conductor one. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

open HurwitzZeta

theorem merge (hp : χ.IsPrimitive) (hq : q ≠ 1) (z : ℂ) :
    whole χ z = (q:ℂ)^(z/2-(1/2+z)) *
      (∑ j, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) (1/2+z) +
       ∑ j, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) (1/2+z)) := by
  rw [whole]
  simp only [ite_eq_right hq,completedLFunction,ZMod.completedLFunction_eq,χ.map_zero' hq,
    χ.sum_eq_zero_of_ne_one (primitive hp hq),mul_zero,zero_div,sub_zero,
    ZMod.completedLFunction₀]
  rw [← mul_add,← mul_assoc,← Complex.cpow_add _ _ (NeZero.ne (q:ℂ)),sub_eq_add_neg]

def sumBound (χ : DirichletCharacter ℂ q) :=
  (∑ j, ‖χ j‖ * bound (hurwitzEvenFEPair (ZMod.toAddCircle j))) +
    ∑ j, ‖χ j‖ * bound (hurwitzOddFEPair (ZMod.toAddCircle j))

theorem small (hp : χ.IsPrimitive) (hq : q ≠ 1) (hz : 0 ≤ z.re) (hy : z.re ≤ 2) :
    ‖whole χ z‖ ≤ sumBound χ := by
  have hl : 0 ≤ (1/2+z).re := by norm_num;linarith
  have hh : (1/2+z).re ≤ 3 := by norm_num;linarith
  have hn : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hs : ‖(q:ℂ)^(z/2-(1/2+z))‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact rpow_le_one_of_one_le_of_nonpos hn (by norm_num;linarith)
  rw [merge hp hq,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hs).trans ((norm_add_le ..).trans
    (add_le_add ((norm_sum_le ..).trans (Finset.sum_le_sum ?_))
      ((norm_sum_le ..).trans (Finset.sum_le_sum ?_))))
  · intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (even_bound _ hl hh) (norm_nonneg _)
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (odd_bound _ hl hh) (norm_nonneg _)

theorem shifted (z : ℂ) :
    ‖1/2+z‖ ≤ ‖z‖+1 ∧ ‖1/2+z-1‖ ≤ ‖z‖+1 := by
  have a : ‖(1:ℂ)/2‖ ≤ 1 := by norm_num
  constructor
  · exact (norm_add_le ..).trans (by linarith)
  rw [show 1/2+z-1 = z-1/2 by ring]
  exact (norm_sub_le ..).trans (by linarith)

def stripC (χ : DirichletCharacter ℂ q) :=
  1 + bound (hurwitzEvenFEPair 0) + |sumBound χ|

theorem strip (hp : χ.IsPrimitive) (hz : 0 ≤ z.re) (hy : z.re ≤ 2) :
    ‖whole χ z‖ ≤ stripC χ * (‖z‖+1)^2 := by
  have hb := bound_nonneg (hurwitzEvenFEPair 0)
  have ht : 1 ≤ (‖z‖+1)^2 := one_le_pow₀ (by simp)
  unfold stripC
  by_cases hq : q = 1
  · have e := even_bound 0 (z := 1/2+z) (by norm_num;linarith) (by norm_num;linarith)
    simp only [whole,ite_eq_left hq,completedRiemannZeta₀]
    refine (norm_add_le ..).trans ?_
    rw [norm_one,norm_mul,norm_mul]
    have v := mul_le_mul (mul_le_mul (shifted z).1 (shifted z).2
      (norm_nonneg _) (by positivity)) e (norm_nonneg _) (by positivity)
    linarith only [ht,v,mul_nonneg (abs_nonneg (sumBound χ)) (sq_nonneg (‖z‖+1))]
  exact (small hp hq hz hy).trans ((le_abs_self _).trans
    ((le_add_of_nonneg_left (show 0 ≤ 1+bound (hurwitzEvenFEPair 0) by positivity)).trans
      (le_mul_of_one_le_right (by positivity) ht)))

end Chi

end Pollock.Jensen
