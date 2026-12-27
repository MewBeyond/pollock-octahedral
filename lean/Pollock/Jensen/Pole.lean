module

public import Pollock.Jensen.Bridge
public import Pollock.Explicit.Character

/-! The two exact pole contributions at conductor one. The real logarithm uses absolute value. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

open Explicit Character

def adjust (q : ℕ) (b : ℝ) :=
  if q = 1 then log (b-1/2) + log (b+1/2) else 0

theorem pole (hb : 0 < b) (hs : q = 1 → b ≠ 1/2) :
    polar q (1/2+b) ≠ 0 ∧ log ‖polar q (1/2+b)‖ = adjust q b := by
  by_cases h : q = 1
  · have t : polar q (1/2+b) = ↑((b-1/2)*(b+1/2)) := by
      rw [polar,ite_eq_left h]
      push_cast
      ring
    have p := sub_ne_zero.mpr (hs h)
    rw [t,Complex.norm_real,Real.norm_eq_abs,log_abs,log_mul p (by positivity),
      adjust,ite_eq_left h]
    exact ⟨by exact_mod_cast mul_ne_zero p (show b+1/2 ≠ 0 by positivity),rfl⟩
  simp [polar,adjust,h]

theorem adjust_deriv (hb : 0 < b) (hs : q = 1 → b ≠ 1/2) :
    HasDerivAt (adjust q) (poleCount q * residues b) b := by
  by_cases h : q = 1
  · have v := (((hasDerivAt_id' b).sub_const (1/2)).log (sub_ne_zero.mpr (hs h))).add
      (((hasDerivAt_id' b).add_const (1/2)).log (show b+1/2 ≠ 0 by positivity))
    convert v using 1
    · ext x; simp [adjust,h]
    simp only [poleCount,ite_eq_left h,residues]
    ring
  unfold adjust
  simpa [poleCount,h] using hasDerivAt_const b (0:ℝ)

theorem adjust_mono (q : ℕ) (hb : 1 < b) : adjust q b ≤ adjust q (b+2) := by
  unfold adjust
  split_ifs
  · exact add_le_add (log_le_log (by linarith) (by linarith))
      (log_le_log (by linarith) (by linarith))
  exact le_rfl

theorem shifts {δ : ℕ} (hδ : δ ≤ 1) (hc : χ (-1) = (-1)^δ) (z : ℂ) :
    gammaFactor χ (1/2+z) = Complex.Gammaℝ (2*(arg δ:ℂ)+z) := by
  interval_cases δ
  · have hχ : χ.Even := by simpa [DirichletCharacter.Even] using hc
    rw [hχ.gammaFactor_def]
    congr 1
    simp only [arg]
    push_cast
    ring
  have hχ : χ.Odd := by simpa [DirichletCharacter.Odd] using hc
  rw [hχ.gammaFactor_def]
  congr 1
  simp only [arg]
  push_cast
  ring

theorem arg_pos (δ : ℕ) : 0 < arg δ := by unfold arg;positivity

end Chi

end Pollock.Jensen
