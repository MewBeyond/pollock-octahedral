module

public import Pollock.Jensen.List
public import Pollock.Poisson.Spectrum

/-! From reflection and critical-line localization to the uncentered real partial fractions. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson

/-- The conductors have already been included and any poles removed.
    Both variables on the left of the strip boundary are centered. -/
structure MatchG (F G : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ G
  symmetry : ∀ z, ‖G (-z)‖ = ‖G z‖
  bridge : ∀ z : ℂ, 0 ≤ z.re → G z = 0 → z.re < 1/2 ∧ F (1/2+z) = 0
  growth : Slow G

namespace MatchG
variable {F G : ℂ → ℂ} (h : MatchG F G) (g : CriticalLine F)
include h g

theorem right_zero {z : ℂ} (hz : 0 ≤ z.re) (h0 : G z = 0) : z.re = 0 := by
  obtain ⟨hx,he⟩ := h.bridge z hz h0
  have t := g _ (by norm_num;linarith) (by norm_num;linarith) he
  norm_num at t
  linarith

theorem aligned : Aligned G := by
  refine ⟨h.entire,fun b _ => h.symmetry b,fun y hy => ?_,h.growth⟩
  rcases le_total 0 y.re with e|e
  · exact h.right_zero g e hy
  have k : G (-y) = 0 := norm_eq_zero.mp (by rw [h.symmetry,hy,norm_zero])
  simpa using h.right_zero g (show 0 ≤ (-y).re by simpa) k

theorem series (hG : Rise G) : ∃ z : ℕ → ℂ,
    (∀ j, 0 < (z j).re ∧ (z j).re < 1) ∧ (∀ j, F (z j) = 0) ∧
    ∀ b : ℝ, 0 < b →
      HasSum (fun n => ((1/2+(b:ℂ)-z n)⁻¹).re) (deriv (height G) b) := by
  have ha := h.aligned g
  obtain ⟨w,hz,hf⟩ := ha.enumerate hG
  have e (j : ℕ) : (w j).re = 0 := ha.axis _ (hz j)
  have p (j : ℕ) : (1/2+w j).re = 1/2 := by norm_num [e]
  refine ⟨fun j => 1/2+w j,fun j => by rw [p];norm_num,
    fun j => (h.bridge _ (e j).ge (hz j)).2,fun b hb => (hf b hb).congr_fun fun n => ?_⟩
  simp only [hadamard_term (p n),Complex.add_im,Complex.div_ofNat_im,Complex.one_im,
    zero_div,zero_add]

end MatchG

end Pollock.Jensen
