module

public import Pollock.Cusp.Expansion
public import Pollock.Cusp.Cosets

/-! A strip description of the standard domain. The height is
    y = x + 43/50 and the horizontal variable is t. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open MeasureTheory Real Set

def strip := Icc (-(1:ℝ)/2) (1/2)

theorem height_pos {t y : ℝ} (ht : t ∈ strip) (hy : 0 < y) (h : 1 ≤ t^2+y^2) :
    43/50 < y := by
  have ht' : -(1:ℝ)/2 ≤ t ∧ t ≤ 1/2 := ht
  nlinarith

variable {N d : ℕ} {r : Bottom N d}

def weighted (a : Average) (p : Row.Lift r) (x t : ℝ) :=
  if 1 ≤ t^2+(x+43/50)^2 then
    ‖transform a p (coordinate x t)‖^2 * (x+43/50) ^ ((1:ℝ)/2-1)
  else 0

def horizontal (a : Average) (p : Row.Lift r) (x : ℝ) :=
  ∫ t in strip, weighted a p x t

theorem weighted_nonneg (a : Average) (p : Row.Lift r) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    0 ≤ weighted a p x t := by unfold weighted; split <;> positivity

theorem horizontal_nonneg (a : Average) (p : Row.Lift r) {x : ℝ} (hx : 0 < x) :
    0 ≤ horizontal a p x := setIntegral_nonneg measurableSet_Icc fun t _ =>
  weighted_nonneg a p hx t

@[fun_prop] theorem theta_measurable (q : Integral) : Measurable (theta q) := by
  unfold theta
  apply Measurable.tsum
  intro v
  unfold Jacobi.direct Jacobi.heat
  fun_prop

@[fun_prop] theorem cusp_measurable (a : Average) : Measurable a.cusp := by
  unfold Average.cusp
  fun_prop

@[fun_prop] theorem transform_measurable (a : Average) (p : Row.Lift r) :
    Measurable (transform a p) := by
  unfold transform Row.Lift.move Row.Lift.norming Row.Lift.den
  fun_prop

theorem measurable (a : Average) (p : Row.Lift r) :
    Measurable (fun z : ℝ × ℝ => weighted a p z.1 z.2) := by
  unfold weighted coordinate
  apply Measurable.ite (measurableSet_le _ _) <;> fun_prop

theorem pointwise (a : Average) (p : Row.Lift r) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    weighted a p x t ≤ ((radical (p.c.gcd 29640):ℝ)*K)*integrand x := by
  unfold weighted
  split
  case isFalse => unfold K integrand; positivity
  have e := average_bound a p hx t
  have h := Real.rpow_le_rpow_of_nonpos hx (show x ≤ x+43/50 by linarith)
    (show (1:ℝ)/2-1 ≤ 0 by norm_num)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e 2) h (by positivity)
    (by positivity)).trans (le_of_eq ?_)
  unfold singleBound K integrand
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (by norm_num :
    (0:ℝ) ≤ (50/43:ℝ)^3)]
  rw [sq (exp _), ← Real.exp_add,add_halves]
  ring

theorem finite (a : Average) (p : Row.Lift r) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (weighted a p x) strip := by
  have m : Measurable (weighted a p x) :=
    (measurable a p).comp (measurable_const.prodMk measurable_id)
  apply Integrable.mono' (g := fun _ => ((radical (p.c.gcd 29640):ℝ)*K)*integrand x)
    (integrableOn_const measure_Icc_lt_top.ne) m.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg a p hx t)]
    exact pointwise a p hx t

theorem horizontal_bound (a : Average) (p : Row.Lift r) {x : ℝ} (hx : 0 < x) :
    horizontal a p x ≤ ((radical (p.c.gcd 29640):ℝ)*K)*integrand x := by
  have h := setIntegral_mono_on (finite a p hx)
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
    (g := fun _ => ((radical (p.c.gcd 29640):ℝ)*K)*integrand x)
    fun t _ => pointwise a p hx t
  unfold strip at h
  rw [setIntegral_const,Real.volume_real_Icc,show max ((1:ℝ)/2 - -1/2) 0 = 1 by norm_num,
    one_smul] at h
  exact h

theorem vertical (a : Average) (p : Row.Lift r) :
    IntegrableOn (horizontal a p) (Ioi 0) := by
  have m : StronglyMeasurable (horizontal a p) :=
    (measurable a p).stronglyMeasurable.integral_prod_right' (ν := volume.restrict strip)
  apply Integrable.mono' (Integrable.const_mul integrable ((radical (p.c.gcd 29640):ℝ)*K))
    m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (horizontal_nonneg a p hx)]
  exact horizontal_bound a p hx

end Pollock.Waibel
