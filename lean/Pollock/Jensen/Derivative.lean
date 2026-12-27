module
public import Mathlib.Analysis.Calculus.SmoothSeries

public import Pollock.Jensen.Limit
public import Pollock.Poisson.Comparison

/-! Differentiation on a fixed positive neighbourhood, with the series majorant obtained above. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson.Side

def terms (F : ℂ → ℂ) (y : ℂ) (u : ℝ) := (mult F y:ℝ)*base u y.im
def major (F : ℂ → ℂ) (u : ℝ) (y : ℂ) := 22/u * target F (u/2) (u/4) y

variable {F : ℂ → ℂ} {u x : ℝ}

theorem slope (hx : 0 < x) (c : ℝ) (y : ℂ) :
    HasDerivAt (fun b => target F b c y) (terms F y x) x := by
  have e := (((((hasDerivAt_id' x).pow 2).add_const (y.im^2)).log
    (show x^2+y.im^2 ≠ 0 by positivity)).sub_const (log (c^2+y.im^2))).div_const (2:ℝ)
  convert e.const_mul (mult F y:ℝ) using 1
  · rfl
  simp only [terms,base,Pi.pow_apply]
  push_cast
  ring

theorem lower (hu : 0 < u) (v : ℝ) :
    2*u/((u/2)^2+v^2) ≤ (22/u)*increment (u/2) (u/4) v := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < ((u/4)^2+v^2)/((u/2)^2+v^2))
  rw [log_div (by positivity) (by positivity)] at h
  unfold increment
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (1-((u/4)^2+v^2)/((u/2)^2+v^2))/2 ≤
      (log ((u/2)^2+v^2)-log ((u/4)^2+v^2))/2 by linarith) (by positivity))
  field_simp
  nlinarith [sq_nonneg u]

theorem envelope (hu : 0 < u) (hx : x ∈ Ioo (u/2) (2*u)) (y : ℂ) :
    ‖terms F y x‖ ≤ major F u y := by
  have ht : 0 < u/2 := by positivity
  have hp := ht.trans hx.1
  have e : base x y.im ≤ 2*u/((u/2)^2+y.im^2) := by
    unfold base
    gcongr
    · exact hx.2.le
    exact hx.1.le
  rw [Real.norm_of_nonneg (show 0 ≤ terms F y x by unfold terms base;positivity),
    major,target,mul_left_comm,terms]
  exact mul_le_mul_of_nonneg_left (e.trans (lower hu _)) (by positivity)

namespace Aligned

theorem fractions (h : Aligned F) (hu : 0 < u) :
    HasSum (fun y => terms F y u) (deriv (height F) u) := by
  have w : u ∈ Ioo (u/2) (2*u) := ⟨by linarith,by linarith⟩
  have ht : 0 < u/2 := by positivity
  have hm : Summable (major F u) :=
    (h.sum_inc ht (show 0 < u/4 by positivity)).summable.mul_left (22/u)
  have t := hasDerivAt_tsum_of_isPreconnected (g := fun y b => target F b u y) (g' := terms F)
    hm isOpen_Ioo (convex_Ioo (u/2) (2*u)).isPreconnected
    (fun y _ hx => slope (ht.trans hx.1) u y)
    (fun y _ hx => envelope hu hx y) w (h.sum_inc hu hu).summable w
  have d : HasDerivAt (height F) (∑' y, terms F y u) u := by
    refine (t.add_const (height F u)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu] with x hx
    rw [(h.sum_inc hx hu).tsum_eq,sub_add_cancel]
  rw [d.deriv]
  exact (hm.of_norm_bounded (fun y => envelope hu w y)).hasSum

end Aligned

end Pollock.Jensen
