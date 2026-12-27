module

public import Pollock.Jensen.Entire

/-! Every completed zero on the right half of the centered plane is a genuine nontrivial L-zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

theorem right {s : ℂ} (hs : 0 < s.re) :
    completedLFunction χ s = gammaFactor χ s * χ.LFunction s := by
  have e : s ≠ 0 := by rintro rfl;norm_num at hs
  have k : gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with h|h
    · rw [h.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hs
    rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp;linarith)
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl e),mul_div_cancel₀ _ k]

theorem no_pole (hp : χ.IsPrimitive) {s : ℂ} (hs : q = 1 → s ≠ 1) :
    χ ≠ 1 ∨ s ≠ 1 := by
  rcases eq_or_ne q 1 with h|h
  · exact .inr (hs h)
  exact .inl (primitive hp h)

theorem bridge (hp : χ.IsPrimitive) (hz : 0 ≤ z.re) (he : whole χ z = 0) :
    z.re < 1/2 ∧ χ.LFunction (1/2+z) = 0 := by
  have t : q = 1 → 1/2+z ≠ 1 := by
    intro h u
    have e : z = 1/2 := by linear_combination u
    rw [e,singular h] at he
    exact one_ne_zero he
  have h0 : 1/2+z ≠ 0 := by intro h;apply_fun Complex.re at h;norm_num at h;linarith
  have hn : polar q (1/2+z) ≠ 0 := by
    unfold polar
    split_ifs with h
    · exact mul_ne_zero h0 (sub_ne_zero.mpr (t h))
    exact one_ne_zero
  rw [clean hz t] at he
  have hu := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero hn (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne _))))
  have hv : χ.LFunction (1/2+z) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl h0),hu,zero_div]
  exact ⟨lt_of_not_ge fun hw => χ.LFunction_ne_zero_of_one_le_re
    (no_pole hp t) (by norm_num;linarith) hv,hv⟩

theorem matching (hp : χ.IsPrimitive) (hr : χ.IsQuadratic) (hg : Slow (whole χ)) :
    MatchG χ.LFunction (whole χ) :=
  ⟨entire hp,symmetry hp hr,fun _ => bridge hp,hg⟩

end Chi

end Pollock.Jensen
