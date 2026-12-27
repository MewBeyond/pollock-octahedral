module

public import Pollock.Jensen.Gamma

/-! Standard, twisted and adjoint completions. The functional equation supplies the reflection. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson

/-- Completion in the centered variable. The scalar exp(Cz) has
    C = (log conductor)/2. Only the absolute-value symmetry is needed. -/
structure Completed {s : Side} (A : Arch s) (C : ℝ) (F : ℂ → ℂ) where
  G : ℂ → ℂ
  entire : Differentiable ℂ G
  growth : Slow G
  symmetry : ∀ z, ‖G (-z)‖ = ‖G z‖
  right : ∀ z : ℂ, 0 ≤ z.re →
    G z = Complex.exp (C*z) * (∏ i, Complex.Gammaℝ (2*(A.z i:ℂ)+z)) * F (1/2+z)
  holomorphic : Differentiable ℂ F
  boundary : ∀ z : ℂ, 1 ≤ z.re → F z ≠ 0
  limit : Tendsto (along F) atTop (𝓝 1)

namespace Completed
variable {s : Side} {A : Arch s} {C : ℝ} {F : ℂ → ℂ} (h : Completed A C F) {b : ℝ}

theorem arch_pos (A : Arch s) (i : Fin A.d) : 0 < A.z i := by linarith [(A.interval i).1]

theorem arch_nonzero (A : Arch s) {z : ℂ} (hz : 0 ≤ z.re) (i : Fin A.d) :
    Complex.Gammaℝ (2*(A.z i:ℂ)+z) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  norm_num
  linarith [arch_pos A i]

include h in
theorem regular : Regular F :=
  ⟨h.holomorphic,fun r hr => h.boundary _ (by simpa),h.limit⟩

theorem matching : MatchG F h.G := by
  refine ⟨h.entire,h.symmetry,fun z hz e => ?_,h.growth⟩
  rw [h.right z hz] at e
  have hn := mul_ne_zero (Complex.exp_ne_zero ((C:ℂ)*z))
    ((Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun i _ => arch_nonzero A hz i))
  have hf := (mul_eq_zero.mp e).resolve_left hn
  exact ⟨lt_of_not_ge fun hw => h.boundary _ (by norm_num;linarith) hf,hf⟩

theorem formula (hb : 0 < b) (hn : along F b ≠ 0) :
    height h.G b = C*b + (∑ i, archLog (A.z i) b) + logAbs F b := by
  have e : 0 ≤ (b:ℂ).re := by simpa using hb.le
  have t (i : Fin A.d) (_ : i ∈ Finset.univ) :
      ‖Complex.Gammaℝ (2*(A.z i:ℂ)+b)‖ ≠ 0 := norm_ne_zero_iff.mpr (arch_nonzero A e i)
  unfold along at hn
  rw [height,h.right _ e,norm_mul,norm_mul,Complex.norm_exp,norm_prod,
    log_mul (mul_ne_zero (exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr t))
      (norm_ne_zero_iff.mpr hn),
    log_mul (exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr t),log_exp,log_prod t,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  exact congrArg (fun x => C*b+x+logAbs F b) (Finset.sum_congr rfl
    (fun i _ => arch_value (arch_pos A i) hb))

theorem rise_gamma (A : Arch s) :
    Tendsto (fun b => ∑ i, (archLog (A.z i) (b+2) - archLog (A.z i) b)) atTop atTop := by
  have hs : (Finset.univ : Finset (Fin A.d)).Nonempty :=
    ⟨⟨0,by cases A <;> decide⟩,Finset.mem_univ _⟩
  generalize (Finset.univ : Finset (Fin A.d)) = u at hs ⊢
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using arch_rise (arch_pos A a)
  | cons a t hn _ ih => simpa only [Finset.sum_cons] using
      (arch_rise (arch_pos A a)).atTop_add_atTop ih

theorem rise : Rise h.G := by
  have ht := (tendsto_const_nhds (x := 2*C)).add_atTop (rise_gamma A)
  apply (ht.atTop_add (log_limit h.limit)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  have t (x : ℝ) (hx : 1 < x) : along F x ≠ 0 := h.boundary _ (by norm_num;linarith)
  rw [h.formula (by linarith) (t (b+2) (by linarith)),h.formula (by linarith) (t b hb),
    Finset.sum_sub_distrib]
  ring

theorem derivative (hb : 0 < b) (hn : along F b ≠ 0) :
    deriv (height h.G) b = C + A.atRay b + realSlope F b := by
  have d := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => arch_deriv (arch_pos A i) hb)
  have v := ((((hasDerivAt_id' b).const_mul C).add d).add (logarithmic h.holomorphic hn))
  have e : HasDerivAt (height h.G) (C + A.atRay b + realSlope F b) b := by
    rw [mul_one] at v
    apply v.congr_of_eventuallyEq
    have u : ContinuousAt (along F) b :=
      (h.holomorphic.continuous.continuousAt.comp (show ContinuousAt
        (fun x : ℝ => 1/2+(x:ℂ)) b by fun_prop))
    filter_upwards [lt_mem_nhds hb,u.eventually_ne hn] with y hy he
    exact h.formula hy he
  exact e.deriv

include h in
theorem spectrum (g : CriticalLine F) : Nonempty (Spectrum A C F) := by
  obtain ⟨z,hs,hz,hf⟩ := h.matching.series g h.rise
  exact ⟨z,hs,hz,fun b hb hn => h.derivative hb hn ▸ hf b hb⟩

end Completed

end Pollock.Jensen
