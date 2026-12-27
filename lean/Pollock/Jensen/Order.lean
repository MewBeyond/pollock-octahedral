module

public import Pollock.Jensen.HalfPlane

/-! Subquadratic logarithmic growth of the completed primitive character, including the pole-removed zeta function. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

def majorC (χ : DirichletCharacter ℂ q) := stripC χ + 2*upper χ

theorem major_pos (χ : DirichletCharacter ℂ q) :
    1 ≤ stripC χ ∧ stripC χ ≤ majorC χ ∧ 2*upper χ ≤ majorC χ := by
  unfold majorC stripC
  have t := upper_nonneg χ
  have u := bound_nonneg (HurwitzZeta.hurwitzEvenFEPair 0)
  constructor
  · linarith [abs_nonneg (sumBound χ)]
  constructor <;> linarith [abs_nonneg (sumBound χ)]

theorem scale_lower (q : ℕ) [NeZero q] {R : ℝ} (hR : 2 ≤ R) :
    (R+1)^2 ≤ scale q R := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  unfold scale
  exact (pow_le_pow_left₀ (by linarith) (by linarith : R+1 ≤ 2*R) 2).trans
    ((le_mul_of_one_le_right (sq_nonneg _) (one_le_rpow h (by linarith : 0 ≤ R))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow (by linarith) (by linarith))))

theorem right_bound (hp : χ.IsPrimitive) (hz : 0 ≤ z.re) (hR : 2 ≤ ‖z‖) :
    ‖whole χ z‖ ≤ scale q ‖z‖ * majorC χ := by
  obtain ⟨h₁,h₂,h₃⟩ := major_pos χ
  rcases le_total 2 z.re with h|h
  · exact (outer χ h).trans (mul_le_mul_of_nonneg_left h₃ (by unfold scale;positivity))
  rw [mul_comm]
  exact (strip hp hz h).trans (mul_le_mul h₂ (scale_lower q hR)
    (sq_nonneg _) (by linarith))

theorem limit (q : ℕ) [NeZero q] {C : ℝ} (hc : 0 < C) :
    Tendsto (fun R => log (scale q R * C) / R^2) atTop (𝓝 0) := by
  have u : Tendsto (fun R : ℝ => log R/R) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have v (c : ℝ) : Tendsto (fun R : ℝ => c/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu := (v (log 2)).add u
  have t := ((((hu.const_mul 2).div_atTop tendsto_id).add (v (L q))).add
    (hu.const_mul 2)).add ((v (log C)).div_atTop tendsto_id)
  simp only [mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  rw [scale,log_mul (by positivity) hc.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_rpow hq,log_rpow (by positivity),
    log_mul (by positivity) hR.ne',L]
  simp only [id_eq]
  push_cast
  field_simp

theorem slow (hp : χ.IsPrimitive) (hr : χ.IsQuadratic) : Slow (whole χ) := by
  have hC := (major_pos χ).1.trans (major_pos χ).2.1
  refine ⟨fun R => log (scale q R * majorC χ),limit _ (by linarith),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR z he
  by_cases t : whole χ z = 0
  · rw [t,norm_zero,log_zero]
    exact log_nonneg (one_le_mul_of_one_le_of_one_le
      ((one_le_pow₀ (by linarith : 1 ≤ R+1)).trans (scale_lower _ hR)) hC)
  apply log_le_log (norm_pos_iff.mpr t)
  subst R
  rcases le_total 0 z.re with h|h
  · exact right_bound hp h hR
  simpa only [symmetry hp hr,norm_neg] using
    right_bound hp (show 0 ≤ (-z).re by simpa) (by rwa [norm_neg])

end Chi

end Pollock.Jensen
