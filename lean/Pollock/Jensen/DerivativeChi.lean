module

public import Pollock.Jensen.Ray

/-! Partial fractions with the exact pole signs at conductor one, valid on both sides of the pole. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

open Explicit Character
variable {δ : ℕ} (hp : χ.IsPrimitive) (hδ : δ ≤ 1) (hc : χ (-1) = (-1)^δ)
include hp hδ hc

theorem derivative (hb : 0 < b) (hs : q = 1 → b ≠ 1/2) (hn : along χ.LFunction b ≠ 0) :
    deriv (height (whole χ)) b =
      poleCount q*residues b + (L q/2+corr δ b) + realSlope χ.LFunction b := by
  have e : q = 1 → 1/2+(b:ℂ) ≠ 1 := by
    intro h he
    apply_fun Complex.re at he
    norm_num at he
    exact hs h (by linarith)
  have d := differentiableAt_LFunction χ _ (no_pole hp e).symm
  have v := ((adjust_deriv hb hs).add (((hasDerivAt_id' b).const_mul (L q/2)).add
    (arch_deriv (arg_pos δ) hb))).add (slope_at d hn)
  rw [mul_one] at v
  apply HasDerivAt.deriv
  refine v.congr_of_eventuallyEq ?_
  have u : ContinuousAt (along χ.LFunction) b := ContinuousAt.comp (f := fun x : ℝ => 1/2+(x:ℂ)) d.continuousAt (show ContinuousAt
    (fun x : ℝ => 1/2+(x:ℂ)) b by fun_prop)
  have t : ∀ᶠ x in 𝓝 b, q = 1 → x ≠ 1/2 := by
    by_cases h : q = 1
    · exact (eventually_ne_nhds (hs h)).mono (fun _ a _ => a)
    exact Eventually.of_forall (fun _ he => (h he).elim)
  filter_upwards [lt_mem_nhds hb,u.eventually_ne hn,t] with y hy he hw
  exact formula hδ hc hy hw he

theorem produce (hr : χ.IsQuadratic) (hg : Slow (whole χ)) (g : CriticalLine χ.LFunction) :
    Nonempty (Zeros χ δ) := by
  obtain ⟨z,hs,hz,hf⟩ := (matching hp hr hg).series g (rise hδ hc)
  exact ⟨z,hs,hz,fun b hb ht hn => derivative hp hδ hc hb ht hn ▸ hf b hb⟩

end Chi

end Pollock.Jensen
