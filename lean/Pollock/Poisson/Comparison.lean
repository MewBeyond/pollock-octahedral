module

public import Pollock.Sharp.Arch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The two Poisson kernel comparators. At the central point subtract
    the minorant, and for the reciprocal subtract from the majorant. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real

inductive Side where
  | central
  | edge

namespace Side
def sign : Side → ℝ
  | .central => 1
  | .edge => -1

def start : Side → ℝ
  | .central => 0
  | .edge => 1/2

def radius (l a : ℝ) := exp (-(a*l))
def base (a v : ℝ) := a/(a^2+v^2)
def comp (s : Side) (l a v : ℝ) :=
  (1+radius l a ^ 2 - 2 * radius l a * cos (l*v))/(1+s.sign * radius l a)^2 * base a v
def gap (s : Side) (l a v : ℝ) := s.sign * (base a v - s.comp l a v)

def transform (s : Side) (l a u : ℝ) :=
  if u < l then (exp (-(a*u)) - radius l a ^ 2 * exp (a*u))/(1+s.sign * radius l a)^2
  else 0

def loss (s : Side) (l a u : ℝ) := s.sign * (exp (-(a*u)) - s.transform l a u)
def mass (s : Side) (l a : ℝ) := 2*radius l a / (1+s.sign * radius l a)
def slope : Side → ℝ → ℝ → ℝ
  | .central, l, a => a * central.mass l a
  | .edge, l, a => 2*a*radius l a / (1-radius l a)^2

variable {s : Side} {l a u : ℝ}

theorem start_nonneg (s : Side) : 0 ≤ s.start := by cases s <;> norm_num [start]

theorem radius_bounds (hl : 0 < l) (ha : 0 < a) :
    0 < radius l a ∧ radius l a < 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by nlinarith)⟩

theorem denom (s : Side) (hl : 0 < l) (ha : 0 < a) : 0 < 1+s.sign*radius l a := by
  have h := radius_bounds hl ha
  cases s <;> norm_num [sign] <;> linarith

theorem mass_pos (s : Side) (hl : 0 < l) (ha : 0 < a) : 0 < s.mass l a :=
  div_pos (mul_pos (by norm_num) (radius_bounds hl ha).1) (denom s hl ha)

theorem at_zero (s : Side) (hl : 0 < l) (ha : 0 < a) : s.loss l a 0 = s.mass l a := by
  have h := denom s hl ha
  simp only [loss,transform,ite_eq_left hl, mul_zero,neg_zero,exp_zero,mul_one,mass]
  field_simp
  cases s <;> simp only [sign] <;> ring

theorem gap_nonneg (s : Side) (hl : 0 < l) (ha : 0 < a) (v : ℝ) :
    0 ≤ s.gap l a v := by
  have hb : 0 ≤ base a v := div_nonneg ha.le (by positivity)
  obtain ⟨hr,h₁⟩ := radius_bounds hl ha
  have h := denom s hl ha
  rw [gap,comp,← one_sub_mul,← mul_assoc]
  refine mul_nonneg ?_ hb
  cases s <;> simp only [sign] at h ⊢
  · rw [one_mul,sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith [Real.neg_one_le_cos (l*v)]
  · rw [neg_one_mul,neg_nonneg,sub_nonpos,le_div_iff₀ (by positivity)]
    nlinarith [Real.cos_le_one (l*v)]

theorem low_line (hl : 0 < l) (ha : 0 < a) (hu : 0 ≤ u) :
    central.loss l a 0 - central.loss l a u ≤ central.slope l a * u := by
  rw [at_zero _ hl ha, slope]
  have h₀ : central.mass l a * exp (-(a*u)) ≤ central.loss l a u := by
    obtain ⟨hr,h₁⟩ := radius_bounds hl ha
    simp only [loss,sign,one_mul,transform,mass]
    split
    · have h : exp (-(a*u)) ≤ exp (a*u) := exp_le_exp.mpr (by nlinarith)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (radius l a))]
    · rw [sub_zero]
      apply mul_le_of_le_one_left (exp_pos _).le
      rw [div_le_one (by positivity)]
      linarith
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(a*u))) (mass_pos central hl ha).le
  linarith only [h₀,h₂]

theorem tangent (x : ℝ) (hx : 0 ≤ x) :
    2*(1-exp (-x)) ≤ x*(1+exp (-x)) := by
  have e := le_log_one_add_of_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hx))
  rw [add_sub_cancel,log_exp,div_le_iff₀ (by linarith [exp_pos x])] at e
  have h := mul_le_mul_of_nonneg_right e (exp_pos (-x)).le
  have one : exp x*exp (-x) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linear_combination h + (x-2)*one

theorem upper_inside {r t x : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1)
    (hr' : r < 1) (bound : 2*(1-t) ≤ x*(1+t)) :
    2*r/(1-r) - ((t-r^2*t⁻¹)/(1-r)^2-t) ≤ 2*x*r/(1-r)^2 := by
  have ht' : 0 < t := hr.trans_le hrt
  have hm : 0 ≤ 2*t-r*t-r := by nlinarith
  have h : 0 ≤ r*(1-t)^2*(2*t-r*t-r) := by positivity
  have u := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*r*t by positivity)
  have hp : 0 < 1-r := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (1-r)^2*t*(1+t) by positivity)
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 1+t by positivity)
  linarith only [h,u]

theorem high_line (hl : 0 < l) (ha : 0 < a) (hu : 0 ≤ u) :
    edge.loss l a 0 - edge.loss l a u ≤ edge.slope l a * u := by
  rw [at_zero _ hl ha,slope]
  obtain ⟨hr,h₁⟩ := radius_bounds hl ha
  have h (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ l) :
      2*radius l a/(1-radius l a) -
        ((exp (-(a*w))-radius l a^2*exp (a*w))/(1-radius l a)^2-exp (-(a*w))) ≤
      2*a*radius l a/(1-radius l a)^2*w := by
    have h₀ : radius l a ≤ exp (-(a*w)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hw' ha.le))
    have t := upper_inside hr h₀ (exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg ha.le hw))) h₁ (tangent (a*w) (mul_nonneg ha.le hw))
    rw [← exp_neg,neg_neg] at t
    convert t using 1
    ring
  simp only [loss,transform,mass,sign,neg_one_mul,← sub_eq_add_neg,neg_sub]
  split
  · rename_i he
    exact h u hu he.le
  · rename_i he
    have hl' := le_of_not_gt he
    have t := h l hl.le le_rfl
    have h₂ : radius l a ^ 2 * exp (a*l) = radius l a := by
      rw [radius,sq,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
    rw [h₂,show exp (-(a*l)) = radius l a from rfl,sub_self,zero_div] at t
    have h₃ : exp (-(a*u)) ≤ radius l a :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hl' ha.le))
    have h₄ := mul_le_mul_of_nonneg_left hl'
      (show 0 ≤ 2*a*radius l a/(1-radius l a)^2 by positivity)
    linarith only [t,h₃,h₄]

theorem slope_bound (s : Side) (hl : 0 < l) (ha : 0 < a) (hu : 0 ≤ u) :
    s.loss l a 0 - s.loss l a u ≤ s.slope l a * u := by
  cases s
  · exact low_line hl ha hu
  · exact high_line hl ha hu

theorem slope_nonneg (s : Side) (hl : 0 < l) (ha : 0 < a) : 0 ≤ s.slope l a := by
  have h := radius_bounds hl ha
  cases s
  · exact mul_nonneg ha.le (mass_pos _ hl ha).le
  · unfold slope
    have ht := h.1
    positivity

end Side
end Pollock.Poisson
