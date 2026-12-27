module

public import Pollock.Cusp.Decay

/-! A Poisson step with a shear depending on the remaining coordinates.
    Only absolutely summable families are rearranged. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Real Complex

variable {a : ℂ} {r : ℝ} {β : Type}

theorem line_shift (ha : 0 < a.re) (hr : 0 < r) (x t h : ℝ) :
    (∑' n : ℤ, bell a r (n+(x+h)) * wave t (n+x)) =
      factor a r * ∑' k : ℤ, bell a⁻¹ r⁻¹ (k-t) * wave k x * wave (k-t) h := by
  have e (n : ℤ) : wave t (n+x) = wave t (n+(x+h)) * wave (-t) h := by
    rw [← add_assoc,wave_add _ _ h,mul_assoc,← add_wave,add_neg_cancel,wave_zero,mul_one]
  simp_rw [e,← mul_assoc]
  rw [tsum_mul_right,line ha hr,mul_assoc,← tsum_mul_right]
  congr 1
  refine tsum_congr fun k => ?_
  rw [wave_add,mul_assoc,mul_assoc,← add_wave,sub_eq_add_neg,mul_assoc]

theorem skew (ha : 0 < a.re) (hr : 0 < r) {g : β → ℂ} (hg : Summable g)
    (x t : ℝ) (h : β → ℝ) :
    (∑' p : β × ℤ, g p.1 * (bell a r (p.2+(x+h p.1)) * wave t (p.2+x))) =
      factor a r * ∑' k : ℤ, (bell a⁻¹ r⁻¹ (k-t) * wave k x) *
        ∑' b, g b * wave (k-t) (h b) := by
  have s : Summable fun p : β × ℤ =>
      g p.1 * (bell a r (p.2+(x+h p.1)) * wave t (p.2+x)) :=
    shear ha hr hg (fun b => x+h b) (by intro b n; simp)
  let f (k : ℤ) (b : β) :=
    (bell a⁻¹ r⁻¹ (k-t) * wave k x) * (g b * wave (k-t) (h b))
  have sw : (∑' b, ∑' k, f k b) = ∑' k, ∑' b, f k b := by
    apply swap (bell_sum (inv_pos ha) (r := r⁻¹) (by positivity) (-t)) hg
    intro k b
    simp [f,sub_eq_add_neg]
  rw [s.tsum_prod]
  calc
    _ = factor a r * ∑' b, ∑' k, f k b := by
      rw [← tsum_mul_left]
      refine tsum_congr fun b => ?_
      simp only
      rw [tsum_mul_left,line_shift ha hr,mul_left_comm]
      congr 1
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by unfold f; ring
    _ = _ := by rw [sw]; simp_rw [f,tsum_mul_left]

end Pollock.Waibel.Jacobi
