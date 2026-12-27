module

public import Pollock.Explicit.Resolvent
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiate the real partial fractions on every open ray bounded away from zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side Finset
namespace Resolvent

variable {C : ℝ} {F : ℂ → ℂ} (S : Spectrum .standard C F)

def loc (j : ℕ) := S.z j-1/2

def kernel (j : ℕ) (u : ℝ) := K (loc S j) u -
  ∑ i, (1/Arch.standard.b i j-K (-(Arch.standard.b i j:ℂ)) u)

def changeRate (j : ℕ) (u : ℝ) := dK (loc S j) u +
  ∑ i, dK (-(Arch.standard.b i j:ℂ)) u

def major (a : ℝ) (j : ℕ) := base a (S.z j).im/a + ∑ i, 1/(Arch.standard.b i j)^2

variable (R : Regular F) (g : CriticalLine F) {u a : ℝ}

include g in
theorem axis (j : ℕ) : (loc S j).re = 0 := by simp [loc,S.critical g j]

theorem imag (j : ℕ) : (loc S j).im = (S.z j).im := by simp [loc]

include g in
theorem rate (j : ℕ) (hu : 0 < u) :
    HasDerivAt (kernel S j) (changeRate S j u) u := by
  have h (i : Fin Arch.standard.d) : (-(Arch.standard.b i j:ℂ)).re ≤ 0 := by
    simpa using (Arch.standard.pos i j).le
  have t := HasDerivAt.fun_sum (u := univ) (fun i _ =>
    (slope (h i) hu).const_sub (1/Arch.standard.b i j))
  simpa only [changeRate,sum_neg_distrib,sub_neg_eq_add] using!
    (slope (axis S g j).le hu).sub t

include g in
theorem rate_le (j : ℕ) (ha : 0 < a) (hu : a ≤ u) :
    ‖changeRate S j u‖ ≤ major S a j := by
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_)))
  · simpa only [imag] using vertical_le (axis S g j) ha hu
  exact fun i _ => real_le (Arch.standard.pos i j) (ha.le.trans hu)

include g R

theorem major_sum (ha : 0 < a) : Summable (major S a) :=
  (((S.real_sum g ha (to_right g R.boundary ha)).div_const a).add
    Arch.standard.moment_series).summable

theorem value (hu : 0 < u) : HasSum (fun n => kernel S n u)
    (C+Arch.standard.base+realSlope F u) := by
  have h := (S.real_sum g hu (to_right g R.boundary hu)).sub (Arch.standard.ray_series hu)
  convert h.congr_fun (g := fun n => kernel S n u) (fun j => ?_) using 1
  · ring
  rw [kernel,vertical (axis S g j),imag,Arch.term]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [negative,laplace,(radial_eval (Arch.standard.pos i j) hu).value]

theorem derivative_sum (hu : 0 < u) :
    HasSum (fun n => changeRate S n u) (deriv (realSlope F) u) := by
  have ha : 0 < u/2 := by positivity
  have h : u ∈ Ioi (u/2) := by change u/2 < u;linarith
  have hi := major_sum S R g ha
  have t := hasDerivAt_tsum_of_isPreconnected (g := kernel S) (g' := changeRate S)
    hi isOpen_Ioi (convex_Ioi (u/2)).isPreconnected
    (fun n _ hx => rate S g n (ha.trans hx))
    (fun n _ hx => rate_le S g n ha (le_of_lt hx))
    h (value S R g hu).summable h
  have d : HasDerivAt (realSlope F) (∑' n, changeRate S n u) u := by
    refine (t.sub_const (C+Arch.standard.base)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu] with x hx
    rw [(value S R g hx).tsum_eq]
    ring
  rw [d.deriv]
  exact (hi.of_norm_bounded (fun n => rate_le S g n ha (le_of_lt h))).hasSum

end Resolvent

end Pollock.Explicit
