module

public import Pollock.Contour.Interval

/-! Absolute majorants for both residue series of the smoothed formula.
    Each trivial pole has displacement at least one from the centre, so
    the trivial series costs at most the gamma moment divided by X. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee.Contour
open Poisson Real Set Finset Side

def term (l u : ℝ) (w : ℂ) :=
  (Complex.exp ((w-u)*l)/(w-u)^2).re

def ordinary {q : ℕ} {F : ℂ → ℂ} (S : Spectrum .standard (L q/2) F) (l u : ℝ) (j : ℕ) :=
  term l u (S.z j - 1/2)

def trivial (l u : ℝ) (j : ℕ) :=
  ∑ i, term l u (-(Arch.standard.b i j : ℂ))

variable {q X : ℕ} {F : ℂ → ℂ} {l u v : ℝ}

theorem majorant (l u : ℝ) (w : ℂ) :
    ‖term l u w‖ ≤ exp ((w.re-u)*l) / ((w.re-u)^2 + w.im^2) := by
  unfold term
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_div,norm_pow,Complex.norm_exp,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    sub_zero,mul_zero,sq]

theorem ordinary_bound (S : Spectrum .standard (L q/2) F) (g : CriticalLine F)
    (hv : 0 < v) (h : v ≤ u) (l : ℝ) (j : ℕ) :
    ‖ordinary S l u j‖ ≤ radius l u/v * Side.base v (S.z j).im := by
  refine (majorant _ _ _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,S.critical g j]
  norm_num [Side.base,radius]
  rw [div_mul_div_comm,mul_comm _ v,mul_div_mul_left _ _ hv.ne']
  gcongr

theorem trivial_term (hx : 1 < X) (hu : 0 < u) (i : Fin Arch.standard.d) (j : ℕ) :
    ‖term (L X) u (-(Arch.standard.b i j : ℂ))‖ ≤
      radius (L X) u / X * (1/(Arch.standard.b i j)^2) := by
  refine (majorant _ _ _).trans ?_
  have h : 1 ≤ Arch.standard.b i j := by
    unfold Arch.b
    linarith [(Arch.standard.interval i).1,Nat.cast_nonneg (α := ℝ) j]
  generalize Arch.standard.b i j = b at h ⊢
  have hb : 0 < b := by linarith
  have hp := Lpos hx
  have ex : exp (L X) = X := Real.exp_log (by exact_mod_cast Nat.zero_lt_of_lt hx)
  simp only [Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  rw [mul_one_div,show -b-u = -(b+u) by ring,neg_sq]
  have hi : exp (-(b+u)*L X) ≤ radius (L X) u / X := by
    rw [show radius (L X) u / X = exp (-(u*L X)-L X) by
      rw [exp_sub,ex,radius]]
    exact exp_le_exp.mpr (by nlinarith)
  unfold radius at *
  gcongr
  linarith

theorem trivial_bound (hx : 1 < X) (hu : 0 < u) (j : ℕ) :
    ‖trivial (L X) u j‖ ≤ radius (L X) u / X * ∑ i, 1/(Arch.standard.b i j)^2 := by
  unfold trivial
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => trivial_term hx hu i j

theorem sum_bound {f g : ℕ → ℝ} (s : HasSum g v)
    (h : ∀ j, ‖f j‖ ≤ g j) : Summable f ∧ ∑' j, f j ≤ v := by
  have d := s.summable.of_norm_bounded h
  exact ⟨d,hasSum_le (fun j => (le_abs_self _).trans (h j)) d.hasSum s⟩

theorem ordinary_sum (S : Spectrum .standard (L q/2) F) (R : Regular F) (g : CriticalLine F)
    (hv : 0 < v) (h : v ≤ u) (l : ℝ) :
    Summable (ordinary S l u) ∧
    ∑' j, ordinary S l u j ≤ radius l u/v * zeros q F v :=
  sum_bound ((count S R g hv).mul_left _) (ordinary_bound S g hv h l)

theorem trivial_sum (hx : 1 < X) (hu : 0 < u) :
    Summable (trivial (L X) u) ∧
    ∑' j, trivial (L X) u j ≤ radius (L X) u / X * 2 := by
  have h := sum_bound (Arch.standard.moment_series.mul_left _) (trivial_bound hx hu)
  rw [Arch.central_moment] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (by nlinarith [pi_lt_d4,pi_pos])
    (by unfold radius;positivity))⟩

end Pollock.Chandee.Contour
