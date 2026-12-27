module

public import Pollock.Explicit.Windows
public import Pollock.Moment.Formula

/-! Write the half-line tent as four ramps. Folding accounts for the factor one half. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Moment
namespace Triangle
open Tent (h hpos)

theorem tip {t : ℝ} (ht : 0 ≤ t) :
    1/h*ramp.window h t = Tent.weight t := by
  rw [Tent.weight,abs_of_nonneg ht]
  change 1/h * max (h-t) 0 = _
  have := hpos
  rcases le_total t h with e|e
  · rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonneg.mpr ((div_le_one hpos).mpr e))]
    field_simp
  rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonpos.mpr ((one_le_div hpos).mpr e)),mul_zero]

theorem pair (c t : ℝ) : Tent.weight (t-(c+h)) =
    (ramp.window (c+2*h) t - 2*ramp.window (c+h) t + ramp.window c t)/h := by
  have w := Tent.side_ramps (-t) (-(c+2*h))
  rw [show -t-(-(c+2*h)+h) = -(t-(c+h)) by ring] at w
  simp only [Tent.ramp,Tent.weight,abs_neg,show -t- -(c+2*h) = c+2*h-t by ring,
    show -t-(-(c+2*h)+h) = c+h-t by ring,
    show -t-(-(c+2*h)+2*h) = c-t by ring] at w
  unfold Tent.weight
  rw [w]
  simp only [Profile.window,Profile.value,ramp]
  simp only [max_comm]

theorem tent {I J : Type} [Countable I] [Countable J] {D : Data I J} (R : D.Ray) {x : ℝ} (hx : 2 ≤ x) (ε : ℝ) :
    D.Identity (Tent.transform ε x) := by
  have hz := Real.log_pos (show 1 < x by linarith)
  have hh := hpos
  have a := (R.formula ramp hpos).scale (1/h)
  have b := (R.formula ramp (show 0 < log x+2*h by linarith))
  have c := (R.formula ramp (show 0 < log x+h by linarith)).scale (-2)
  have d := (R.formula ramp hz)
  refine Data.Identity.congr R (a.add (((b.add c).add d).scale (ε/2/h))) (fun t ht => ?_)
  rw [tip ht,Tent.transform,Tent.center,Tent.right (show h ≤ t+(log x+h) by linarith),
    pair]
  ring

theorem fold (x ε : ℝ) {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ t, f (-t) = f t) :
    Tent.inverse (Tent.transform ε x) f = integrate f (Tent.transform ε x) := by
  let F := fun t => Tent.transform ε x t * f t
  have hf : Integrable F := by
    have a := Tent.translate_ok hc 0
    have b := Tent.translate_ok hc (Tent.center x)
    have c := Tent.translate_ok hc (-Tent.center x)
    apply (a.add ((b.add c).const_mul (ε/2))).congr
    filter_upwards with t
    simp only [Pi.add_apply,F,Tent.transform,sub_zero,sub_neg_eq_add]
    ring
  have hz (t : ℝ) : F (-t) = F t := by
    simp only [F,Tent.transform,he,Tent.weight,abs_neg,
      show -t-Tent.center x = -(t+Tent.center x) by ring,
      show -t+Tent.center x = -(t-Tent.center x) by ring]
    ring
  have a := integral_comp_neg_Ioi 0 F
  simp only [neg_zero,hz] at a
  change (∫ t, F t)/2 = ∫ t in Ioi 0, F t
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hf,compl_Ioi,← a]
  ring

end Triangle

end Pollock.Explicit
