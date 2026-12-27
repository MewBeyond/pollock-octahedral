module

public import Pollock.Explicit.Spectrum

/-! Construct both Poisson comparison identities with the original complex zeros. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
variable {s : Side} {A : Arch s} {C : ℝ} {F : ℂ → ℂ} {c : ℕ → ℕ → ℝ}

theorem comparison_wave (s : Side) {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (v : ℝ) :
    integrate (wave v) (s.transform l u) = s.comp l u v := by
  rw [integrate,← inversion s hl hu,intervalIntegral.integral_of_le hl.le]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self ?_
  intro t ht
  have : l < t := lt_of_not_ge fun h => ht.2 ⟨ht.1,h⟩
  rw [transform,ite_eq_right (not_lt.mpr this.le),zero_mul]

theorem Source.poisson (T : Source A C F c) (g : CriticalLine F) {X : ℕ} (hx : 1 < X) :
    Formula T.spectrum X c := by
  constructor
  intro u hu
  have hl := Chandee.Lpos hx
  have hp := (start_nonneg s).trans_lt hu
  have R := T.ray g
  have E : (terms T.spectrum c).Identity (s.transform (L X) u) :=
    Data.Identity.congr R ((R.formula (hyperbolic hp) hl).scale
      (2*radius (L X) u / (1+s.sign*radius (L X) u)^2)) (fun t _ => comparison hp s t)
  obtain ⟨G,P,hG,hP,hZ⟩ := E.trace
  refine ⟨P,G,hP.congr_fun (fun i => prime_eq c _ i),hG.prod_fiberwise
    (fun _ => hasSum_fintype _),?_⟩
  simp only [terms,zero_mul,zero_add] at hZ
  refine hZ.congr_fun (fun n => ?_)
  rw [ordinate (T.spectrum.critical g n),real_test s hl hp,Complex.ofReal_re,
    comparison_wave s hl hp]

def Source.trace (T : Source A C F c) (g : CriticalLine F) {X : ℕ} (hx : 1 < X) :
    Trace A X C F c := ⟨T.spectrum,T.regular,T.poisson g hx⟩

end Pollock.Explicit
