module

public import Pollock.Moment.Mass

/-! Upper bounds for the first three normalized Hecke polynomials.
    Here and only here the selected prime divides the square multiplier. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

open HeckeAction

def shrink (j : ℕ) (x : ℝ) : ℝ :=
  if j = 2 then (2*x^2+1)/9 else x^2/4

theorem shrink_nonneg (j : ℕ) (x : ℝ) : 0 ≤ shrink j x := by
  unfold shrink
  split <;> positivity

theorem sym_squared {a : ℂ} {x : ℝ} {j : ℕ} (h : ‖a‖ = 1) (t : a+a⁻¹ = (x:ℂ))
    (hx : |x| ≤ 2) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    ‖sym a j‖^2 ≤ ((j:ℝ)+1)^2 * shrink j x := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have hs : x^2 ≤ 4 := by nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2,sq_abs x]
  have e₁ : sym a 1 = (x:ℂ) := by simp [sym,t]
  have e₂ : sym a 2 = ((x^2-1:ℝ):ℂ) := by
    rw [recurrence hn 0, t, e₁]
    simp [sym,sq]
  have e₃ : sym a 3 = ((x*(x^2-2):ℝ):ℂ) := by
    rw [recurrence hn 1,t,e₁,e₂]
    push_cast
    ring
  rcases hj with rfl|rfl|rfl
  · rw [e₁,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_num [shrink]
    linarith
  · rw [e₂,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_num [shrink]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg x)]
  · rw [e₃,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_num [shrink]
    have r : (x^2-2)^2 ≤ 4 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg x)]
    linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg x)]

variable {s p : ℕ} {v x : ℝ} (P : HeckeAction s v)

theorem small_local (hp : p ∈ s.primeFactors)
    (ht : P.alpha p + (P.alpha p)⁻¹ = (x:ℂ)) (hx : |x| ≤ 2)
    {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    ‖P.T p j / (geom p j:ℂ)‖^2 ≤ primeRatio p j * shrink j x := by
  rw [norm_div,div_pow,Complex.norm_natCast,primeRatio,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [P.coefficient hp,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,← pow_mul,mul_comm j 2,pow_mul,
    Real.sq_sqrt (by positivity)]
  have u := sym_squared (P.deligne p hp) ht hx hj
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (p:ℝ)^j by positivity)]

theorem selected (hp : p ∈ s.primeFactors)
    (ht : P.alpha p + (P.alpha p)⁻¹ = (x:ℂ)) (hx : |x| ≤ 2)
    (hj : s.factorization p = 1 ∨ s.factorization p = 2 ∨ s.factorization p = 3) :
    v^2 ≤ ratioSq s * shrink (s.factorization p) x := by
  have eq : v^2 = ‖(v:ℂ)‖^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [eq,P.action,norm_prod,← Finset.prod_pow,ratioSq]
  let u (q : ℕ) := if p = q then shrink (s.factorization p) x else 1
  have hu : (∏ q ∈ s.primeFactors, u q) = shrink (s.factorization p) x := by
    simp [u,hp]
  rw [← hu, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (by intros; positivity)
  intro q hq
  dsimp only [u]
  split
  next he =>
    subst q
    exact small_local P hp ht hx hj
  rw [mul_one]
  exact P.local_bound hq _

end Pollock.Moment
