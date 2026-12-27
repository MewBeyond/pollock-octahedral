module

public import Pollock.Contour.Residues
public import Pollock.Contour.Cut

/-! Use the pointwise contour identity (Chandee, Lemma 2.4), before
    taking any inequalities or integrating. The limit of the logarithmic
    derivative along a cofinal sequence follows by the mean value theorem
    from the limit of the function itself. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee.Contour
open Poisson Real Set Filter Topology Side

structure Formula (q X : ℕ) (F : ℂ → ℂ) (c : Coeff) where
  spectrum : Spectrum .standard (L q/2) F
  regular : Regular F
  residues : ∀ u, a X < u → along F u ≠ 0 →
    -realSlope F u = (∑' i, cut c X u i) +
      (deriv (realSlope F) u + (∑' j, ordinary spectrum (L X) u j) +
        (∑' j, trivial (L X) u j)) / L X

def adjusted (F : ℂ → ℂ) (l u : ℝ) := logAbs F u + realSlope F u/l

variable {q X : ℕ} {F : ℂ → ℂ} {c : Coeff} {u : ℝ}

theorem derivative (R : Regular F) (h : along F u ≠ 0) (l : ℝ) :
    HasDerivAt (adjusted F l) (realSlope F u + deriv (realSlope F) u/l) u := by
  have d : DifferentiableAt ℂ ((deriv F / F) ∘ fun z : ℂ => 1/2+z) u :=
    ((R.entire.deriv _).div (R.entire _) h).comp _ (by fun_prop)
  have t : DifferentiableAt ℝ (realSlope F) u := d.hasDerivAt.real_of_complex.differentiableAt
  exact (logarithmic R.entire h).add (t.hasDerivAt.div_const l)

theorem endpoints (R : Regular F) (g : CriticalLine F) (l : ℝ) :
    ∃ z : ℝ → ℝ, Tendsto z atTop atTop ∧ Tendsto (adjusted F l ∘ z) atTop (𝓝 0) := by
  have lim : Tendsto (logAbs F) atTop (𝓝 0) := by
    simpa using! R.limit.norm.log (by simp)
  let d := fun t : ℝ => max t 1
  have e (t : ℝ) : ∃ w ∈ Ioo (d t) (d t+1),
      realSlope F w = logAbs F (d t+1)-logAbs F (d t) := by
    have h (x : ℝ) (hx : d t ≤ x) :=
      logarithmic R.entire (to_right g R.boundary
        (lt_of_lt_of_le zero_lt_one ((le_max_right t 1).trans hx)))
    obtain ⟨w,hw,s⟩ := exists_hasDerivAt_eq_slope (logAbs F) (realSlope F)
      (lt_add_one (d t)) (fun x hx => (h x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => h x hx.1.le)
    exact ⟨w,hw,by simpa using s⟩
  choose z hz hm using e
  have hd : Tendsto d atTop atTop := tendsto_atTop_mono (fun t => le_max_left t 1) tendsto_id
  have h : Tendsto z atTop atTop := tendsto_atTop_mono (fun t => (hz t).1.le) hd
  have t := (lim.comp h).add (((lim.comp
    (hd.atTop_add (tendsto_const_nhds (x := 1)))).sub (lim.comp hd)).div_const l)
  refine ⟨z,h,?_⟩
  simp only [sub_zero,zero_div,add_zero] at t
  exact t.congr (fun u => by simp only [Function.comp_apply,adjusted,hm u])

def budget (q X : ℕ) (F : ℂ → ℂ) :=
  (zeros q F (a X) / a X + 2/X) / L X

variable (T : Formula q X F c) (g : CriticalLine F)
include T g

theorem estimate (hx : 1 < X) (hl : 3 ≤ L X) (hu : a X < u) :
    -(realSlope F u + deriv (realSlope F) u/L X) ≤
    (∑' i, cut c X u i) + budget q X F * radius (L X) u := by
  have h := T.residues u hu (to_right g T.regular.boundary ((scale hl).1.trans hu))
  have t := (ordinary_sum T.spectrum T.regular g (scale hl).1 hu.le (L X)).2
  have s := (trivial_sum hx ((scale hl).1.trans hu)).2
  have r := div_le_div_of_nonneg_right (add_le_add t s) (Lpos hx).le
  unfold budget
  simp only [div_eq_mul_inv] at h r ⊢
  linarith only [h,r]

theorem integrated (hx : 1 < X) (hl : 3 ≤ L X) (hm : X ≤ 4000) :
    adjusted F (L X) (a X) ≤ polynomial c X +
      budget q X F * exp (-(1/2:ℝ))/L X := by
  have t := (cut_tail c hx hm).add (Tail.exponential (Lpos hx) (a X) (budget q X F))
  have h : radius (L X) (a X) = exp (-(1/2:ℝ)) := by
    have := Lpos hx
    rw [radius,a,show 1/(2*L X)*L X = 1/2 by field_simp]
  rw [h] at t
  exact t.bound _ (fun u => realSlope F u + deriv (realSlope F) u/L X)
    (fun u hu => derivative T.regular (to_right g T.regular.boundary
      ((scale hl).1.trans_le hu)) _) (fun _ hu => estimate T g hx hl hu)
    (endpoints T.regular g _)

end Pollock.Chandee.Contour
