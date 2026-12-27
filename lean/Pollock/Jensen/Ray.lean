module

public import Pollock.Jensen.Pole

/-! The logarithm on the positive ray, including log of the conductor with coefficient one half. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

open Explicit Character

theorem scaling (q : ℕ) [NeZero q] (b : ℝ) :
    log ‖(q:ℂ)^((b:ℂ)/2)‖ = L q/2*b := by
  have t := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos q)
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos t,log_rpow t,
    Complex.div_ofNat_re,Complex.ofReal_re,L]
  ring

variable {δ : ℕ} (hδ : δ ≤ 1) (hc : χ (-1) = (-1)^δ)
include hδ hc

theorem formula (hb : 0 < b) (hs : q = 1 → b ≠ 1/2) (hn : along χ.LFunction b ≠ 0) :
    height (whole χ) b = adjust q b + (L q/2*b + archLog (arg δ) b) + logAbs χ.LFunction b := by
  have e : q = 1 → 1/2+(b:ℂ) ≠ 1 := by
    intro h he
    apply_fun Complex.re at he
    norm_num at he
    exact hs h (by linarith)
  have hw := arch_value (arg_pos δ) hb
  have hp : Complex.Gammaℝ (2*(arg δ:ℂ)+b) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    norm_num
    linarith [arg_pos δ]
  have hn' := Complex.cpow_ne_zero_iff (x := (q:ℂ)) (y := (b:ℂ)/2) |>.mpr (.inl (NeZero.ne _))
  unfold along at hn
  obtain ⟨t,u⟩ := pole hb hs
  rw [height,clean (by simpa using hb.le) e,right (by norm_num;linarith),shifts hδ hc,
    norm_mul,norm_mul,norm_mul,
    log_mul (mul_ne_zero (norm_ne_zero_iff.mpr t) (norm_ne_zero_iff.mpr hn'))
      (mul_ne_zero (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hn)),
    log_mul (norm_ne_zero_iff.mpr t) (norm_ne_zero_iff.mpr hn'),
    log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hn),hw,u,scaling,logAbs,along]
  ring

theorem rise : Rise (whole χ) := by
  have t := ((tendsto_const_nhds (x := L q)).add_atTop (arch_rise (arg_pos δ))).atTop_add
    (log_limit (tends_one χ))
  refine tendsto_atTop_mono' _ ?_ t
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have v (y : ℝ) (hy : 1 < y) : along χ.LFunction y ≠ 0 := by
    apply χ.LFunction_ne_zero_of_one_le_re
    · exact .inr (by intro e;apply_fun Complex.re at e;norm_num at e;linarith)
    norm_num;linarith
  rw [formula hδ hc (by linarith) (fun _ => by linarith) (v (x+2) (by linarith)),
    formula hδ hc (by linarith) (fun _ => by linarith) (v x hx)]
  linarith [adjust_mono q hx]

end Chi

end Pollock.Jensen
