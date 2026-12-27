module

public import Pollock.Moment.PrimeTerms
public import Pollock.Poisson.Integral

/-! Evaluate the one-sided Laplace integrals by splitting a tent into
    positive parts of affine functions. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Tent
open Real MeasureTheory Set Filter Topology Poisson Poisson.Side

def ramp (c u : ℝ) := max 0 (u-c)

variable {b c u x : ℝ}

theorem shifted_linear (hb : 0 < b) (hc : 0 ≤ c) :
    Eval c (fun u => u * radius b u) (c*radius b c/b + radius b c/b^2)
    := by
  apply Eval.prim (fun a => -(a*radius b a/b + radius b a/b^2))
  · intro a _
    convert ((((hasDerivAt_id' a).mul (radius_deriv b a)).div_const b).add
      ((radius_deriv b a).div_const (b^2))).neg using 1
    field_simp
    ring
  · exact fun a ha => mul_nonneg (hc.trans (le_of_lt ha)) (exp_pos _).le
  · simpa using (((linear_zero hb).div_const b).add ((radius_zero hb).div_const (b^2))).neg
  · ring

theorem ramp_integral (hb : 0 < b) (hc : 0 ≤ c) :
    Eval 0 (fun u => ramp c u * radius b u) (radius b c/b^2) := by
  have e : Eval c (fun u => (u-c)*radius b u) (radius b c/b^2) := by
    apply ((shifted_linear hb hc).sub ((radius_integral hb c).scale c)).change
    · intro u _; ring
    · ring
  have he : Eval 0 ((Ioi c).indicator (fun u => (u-c)*radius b u)) (radius b c/b^2) := by
    refine ⟨?_,?_⟩
    · rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
        inter_eq_left.mpr (Ioi_subset_Ioi hc)]
      exact e.ok
    rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hc)]
    exact e.value
  apply he.change _ rfl
  intro u _
  by_cases hu : c < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu),ramp,max_eq_right (sub_nonneg.mpr hu.le)]
  rw [indicator_of_notMem (show u ∉ Ioi c from hu),ramp,
    max_eq_left (sub_nonpos.mpr (le_of_not_gt hu)),zero_mul]

theorem center_ramps (hu : 0 ≤ u) : 1-weight u = (ramp 0 u-ramp h u)/h := by
  rw [weight,abs_of_nonneg hu,ramp,ramp,sub_zero,max_eq_right hu]
  have hh := hpos
  rcases le_total u h with e|e
  · rw [max_eq_left (sub_nonpos.mpr e),max_eq_right (sub_nonneg.mpr ((div_le_one hh).mpr e))]
    ring
  rw [max_eq_right (sub_nonneg.mpr e),max_eq_left (sub_nonpos.mpr ((one_le_div hh).mpr e))]
  field_simp
  ring

theorem side_ramps (u c : ℝ) : weight (u-(c+h)) =
    (ramp c u-2*ramp (c+h) u+ramp (c+2*h) u)/h := by
  have hh := hpos
  unfold ramp weight
  rcases le_total u c with e|e
  · rw [abs_of_nonpos (by linarith : u-(c+h) ≤ 0),max_eq_left (sub_nonpos.mpr
      ((one_le_div hh).mpr (by linarith : h ≤ -(u-(c+h))))),
      max_eq_left (sub_nonpos.mpr e),max_eq_left (sub_nonpos.mpr (by linarith : u ≤ c+h)),
      max_eq_left (sub_nonpos.mpr (by linarith : u ≤ c+2*h))]
    ring
  rcases le_total u (c+h) with f|f
  · rw [abs_of_nonpos (sub_nonpos.mpr f),max_eq_right (sub_nonneg.mpr
      ((div_le_one hh).mpr (by linarith : -(u-(c+h)) ≤ h))),
      max_eq_right (sub_nonneg.mpr e),max_eq_left (sub_nonpos.mpr f),
      max_eq_left (sub_nonpos.mpr (by linarith : u ≤ c+2*h))]
    field_simp
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr f),max_eq_right (sub_nonneg.mpr e),
    max_eq_right (sub_nonneg.mpr f)]
  rcases le_total u (c+2*h) with g|g
  · rw [max_eq_left (sub_nonpos.mpr g),
      max_eq_right (sub_nonneg.mpr ((div_le_one hh).mpr (by linarith)))]
    field_simp
    ring
  rw [max_eq_right (sub_nonneg.mpr g),max_eq_left (sub_nonpos.mpr ((one_le_div hh).mpr
    (by linarith)))]
  field_simp
  ring

theorem laplace_center (j : ℕ) :
    Eval 0 (fun u => radius (shift j) u * (1 - weight u)) (atZero j) := by
  apply (((ramp_integral (pos j) le_rfl).sub (ramp_integral (pos j) hpos.le)).scale (1/h)).change
  · intro u hu
    rw [center_ramps hu.le]
    ring
  · simp only [radius,atZero,top,zero_mul,neg_zero,exp_zero,mul_comm h (shift j)]
    ring

theorem laplace_side (j : ℕ) (hx : 1 ≤ x) :
    Eval 0 (fun u => radius (shift j) u * weight (u-center x))
      (Real.exp (-(shift j * Real.log x)) * (top j)^2 / (h*(shift j)^2)) := by
  have hz := Real.log_nonneg hx
  have hh := hpos
  have e := ramp_integral (pos j) hz
  have f := ramp_integral (pos j) (show 0 ≤ Real.log x+h by linarith)
  have g := ramp_integral (pos j) (show 0 ≤ Real.log x+2*h by linarith)
  apply (((e.sub (f.scale 2)).add g).scale (1/h)).change
  · intro u _
    rw [center,side_ramps]
    ring
  · have e₁ := show -((Real.log x + h) * shift j) =
        -(shift j * Real.log x) + -(shift j*h) by ring
    have e₂ := show -((Real.log x + 2*h) * shift j) =
        -(shift j * Real.log x) + (-(shift j*h) + -(shift j*h)) by ring
    simp only [radius,e₁,e₂,exp_add,top,mul_comm (Real.log x) (shift j)]
    ring

def archTerm (F : ℝ → ℝ) (j : ℕ) :=
  ∫ u in Ioi (0:ℝ), Real.exp (-(shift j * u)) * (F 0 - F u)

theorem laplace (j : ℕ) (hx : 1 ≤ x) (ε : ℝ) :
    Eval 0 (fun u => Real.exp (-(shift j*u))*(transform ε x 0-transform ε x u))
      (atZero j - ε*Real.exp (-(shift j * Real.log x))*(top j)^2 / (2*h*(shift j)^2)) := by
  apply ((laplace_center j).sub ((laplace_side j hx).scale (ε/2))).change
  · intro u hu
    have hc : h ≤ center x := le_add_of_nonneg_left (Real.log_nonneg hx)
    rw [origin hx,transform,right (show h ≤ u + center x by linarith),
      radius,mul_comm u (shift j)]
    ring
  · ring

theorem laplace_even (j : ℕ) (hx : 1 ≤ x) :
    archTerm (transform (-1) x) (2*j) = atZero (2*j) + away x (2*j) := by
  rw [archTerm,(laplace (2*j) hx (-1)).value,away,pow_mul,neg_one_sq,one_pow]
  ring

theorem laplace_odd (j : ℕ) (hx : 1 ≤ x) :
    archTerm (transform 1 x) (2*j+1) = atZero (2*j+1) + away x (2*j+1) := by
  rw [archTerm,(laplace (2*j+1) hx 1).value,away,pow_succ (-1:ℝ),pow_mul,neg_one_sq,one_pow]
  ring

end Pollock.Moment.Tent
