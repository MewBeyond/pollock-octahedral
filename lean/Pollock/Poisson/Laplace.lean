module

public import Pollock.Poisson.Shifts

/-! The gamma term in the explicit formula and its counterpart in
    the partial fractions identity on a positive real ray. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real Finset MeasureTheory Set Side

def laplace (r : ℝ) (f : ℝ → ℝ) :=
  ∫ u in Ioi (0:ℝ), radius r u * (f 0 - f u)

def radial (a u : ℝ) := exp (-(a*u))

variable {r a l : ℝ} {s : Side}

theorem radial_eval (hr : 0 < r) (ha : 0 < a) :
    Eval 0 (fun u => radius r u * (radial a 0 - radial a u)) (1/r - 1/(r+a)) := by
  apply ((radius_integral hr 0).sub (radius_integral (add_pos hr ha) 0)).change
  · intro u _
    simp only [radius,radial,mul_zero,neg_zero,exp_zero,mul_sub,mul_one,← exp_add]
    rw [mul_add,neg_add,mul_comm a]
  simp [radius]

theorem comp_integrable (hr : 0 < r) (s : Side) (l a : ℝ) :
    IntegrableOn (fun u => radius r u * (s.transform l a 0 - s.transform l a u)) (Ioi 0) := by
  let f := fun u => radius r u * (s.transform l a 0 - s.transform l a u)
  have h : IntegrableOn f (Ioo 0 l) := by
    let g := fun u => radius r u * (s.transform l a 0 -
      (exp (-(a*u)) - radius l a ^ 2 * exp (a*u))/(1+s.sign * radius l a)^2)
    have hg : Continuous g := by unfold g radius; fun_prop
    exact (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun u hu => by simp only [g,f,transform,ite_eq_left hu.2]) measurableSet_Ioo
  have w : IntegrableOn f (Ioi 0 ∩ Ici l) := by
    have g := Integrable.mul_const (radius_integral hr 0).ok (s.transform l a 0)
    refine (IntegrableOn.mono_set g inter_subset_left).congr_fun ?_
      (measurableSet_Ioi.inter measurableSet_Ici)
    intro u hu
    simp only [f,transform,ite_eq_right (not_lt.mpr hu.2),sub_zero]
  apply (h.union w).mono_set
  intro u hu
  exact (lt_or_ge u l).imp (fun t => ⟨hu,t⟩) (fun t => ⟨hu,t⟩)

theorem laplace_compare (hr : 0 < r) (s : Side) (hl : 0 < l) (ha : 0 < a) :
    s.sign * (laplace r (radial a) - laplace r (s.transform l a)) ≤
    s.slope l a * (1/r^2) := by
  have h := ((radial_eval hr ha).sub
    (show Eval 0 _ (laplace r (s.transform l a)) from
      ⟨comp_integrable hr s l a,rfl⟩)).scale s.sign
  rw [show laplace r (radial a) = 1/r - 1/(r+a) from (radial_eval hr ha).value]
  refine h.mono ((linear_integral hr).scale _) ?_
  intro u hu
  have t := mul_le_mul_of_nonneg_left (slope_bound s hl ha hu.le)
    (show 0 ≤ radius r u from (exp_pos _).le)
  unfold loss at t
  unfold radial
  linarith only [t]

namespace Arch

variable (A : Arch s)

def term (f : ℝ → ℝ) (j : ℕ) :=
  ∑ i, laplace (A.b i j) f

def atRay (a : ℝ) :=
  ∑ i, (digam (A.z i+a/2) - log π)/2

theorem ray_series (ha : 0 < a) :
    HasSum (A.term (radial a)) (A.atRay a - A.base) := by
  unfold atRay base term
  rw [← sum_sub_distrib]
  apply hasSum_sum (f := fun i j => laplace (A.b i j) (radial a))
  intro i _
  have hz := (A.interval i).1
  have h := ((psi_expansion (show 1/2 ≤ A.z i+a/2 by linarith)).sub
    (psi_expansion hz)).div_const 2
  convert h.congr_fun (g := fun j => laplace (A.b i j) (radial a)) (fun j => ?_) using 1
  · ring
  rw [laplace,(radial_eval (A.pos _ _) ha).value]
  unfold psi b
  have t : 0 < (j:ℝ)+A.z i := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have u : 0 < (j:ℝ)+(A.z i+a/2) := by linarith
  have v : 0 < 2*((j:ℝ)+A.z i)+a := by linarith
  field_simp
  ring

theorem line (hl : 0 < l) (ha : 0 < a) {x : ℝ}
    (h : HasSum (A.term (s.transform l a)) x) :
    s.sign * (A.atRay a - A.base - x) ≤ A.moment*s.slope l a := by
  rw [mul_comm A.moment]
  refine hasSum_le ?_ (((A.ray_series ha).sub h).mul_left s.sign)
    (A.moment_series.mul_left (s.slope l a))
  intro j
  unfold term
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => laplace_compare (A.pos i j) s hl ha

end Arch
end Pollock.Poisson
