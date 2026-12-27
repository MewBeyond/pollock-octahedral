module

public import Pollock.EulerBounds

/-! A real logarithmic derivative argument under the critical-line hypothesis.
    Integration is implemented by a monotone difference of primitives. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge

open Set

def kernel (x g : ℝ) := (x-1/2)/((x-1/2)^2+g^2)
def J := (7/10:ℝ)*Real.log (7/5)

theorem b_ge : 1 ≤ b := by norm_num [b]

theorem J_bounds : 1/5 ≤ J ∧ J ≤ 0.236 := by
  have e := Chandee.log_hi (x := 7) (y := 5) (k := 337) (d := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have l := Chandee.log_lo (x := 7) (y := 5) (k := 30) (d := 100)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at e l
  unfold J
  constructor <;> linarith

theorem J_lower : 0.235 ≤ J := by
  have h := Chandee.log_lo (x := 7) (y := 5) (k := 336) (d := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h
  unfold J
  linarith

theorem kernel_le {x : ℝ} (h : x ∈ Icc 1 b) (g : ℝ) :
    kernel x g ≤ 0.7/(x-1/2)*kernel b g := by
  have a : 0 < x-1/2 := by linarith [h.1]
  have e : x-1/2 ≤ 0.7 := by unfold b at h; linarith [h.2]
  unfold kernel
  rw [show b-1/2 = 0.7 by norm_num [b]]
  generalize x-1/2 = y at a e ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.le e 2) (sq_nonneg g)]

def logAbs (F : ℂ → ℂ) (x : ℝ) := Real.log ‖F x‖

/-- The symmetrically paired Hadamard formula on [1,6/5]. The ordinates
    are listed with multiplicity, including negative ordinates and real zeros.
    The gamma function here is the logarithmic derivative of the real factors. -/
structure Trace (F : ℂ → ℂ) (C d : ℝ) where
  G : ℝ → ℝ
  r : ℝ → ℝ
  ordinate : ℕ → ℝ
  logDerivative : ∀ x ∈ Icc 1 b, HasDerivAt (logAbs F) (r x) x
  gammaNonpos : G b ≤ 0
  gammaBound : ∀ x ∈ Icc 1 b, G b-G x ≤ d/2*(b-x)
  zeros : ∀ x ∈ Icc 1 b, HasSum (fun n => kernel x (ordinate n)) (C+G x+r x)

variable {F : ℂ → ℂ} {C d : ℝ}

theorem compare_primitive {f g f' g' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 1 b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc 1 b, HasDerivAt g (g' t) t)
    (he : ∀ t ∈ Icc 1 b, f' t ≤ g' t) {x : ℝ} (hx : x ∈ Icc 1 b) :
    f b-f x ≤ g b-g x := by
  have e (t : ℝ) (ht : t ∈ Icc 1 b) :
      HasDerivAt (g-f) (g' t-f' t) t := (hg t ht).sub (hf t ht)
  have h : MonotoneOn (g-f) (Icc 1 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t-f' t)
      (convex_Icc ..) (fun t ht => (e t ht).continuousAt.continuousWithinAt)
      (fun t ht => (e t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (he t (interior_subset ht)))
  have i := h hx (right_mem_Icc.mpr b_ge) hx.2
  simp only [Pi.sub_apply] at i
  linarith

theorem gamma_lip (T : Trace F C d) {x : ℝ} (hx : x ∈ Icc 1 b) :
    T.G b-T.G x ≤ d/2*(b-x) := T.gammaBound x hx

def comparison (T : Trace F C d) (x : ℝ) :=
  0.7*(C+T.G b+T.r b)*Real.log (x-1/2) - (C+T.G b)*x - d/4*(b-x)^2

def comparison' (T : Trace F C d) (x : ℝ) :=
  0.7/(x-1/2)*(C+T.G b+T.r b) - (C+T.G b) + d/2*(b-x)

theorem comparison_deriv (T : Trace F C d) (x : ℝ) (hx : x ∈ Icc 1 b) :
    HasDerivAt (comparison T) (comparison' T x) x := by
  have h := (((((hasDerivAt_id' x).sub_const (1/2)).log (by
    change x-1/2 ≠ 0; linarith [hx.1])).const_mul (0.7*(C+T.G b+T.r b))).sub
    ((hasDerivAt_id' x).const_mul (C+T.G b))).sub
      ((((hasDerivAt_id' x).const_sub b).pow 2).const_mul (d/4))
  convert h using 1
  · rfl
  · unfold comparison'
    norm_num
    ring

theorem comparison_bound (T : Trace F C d) (x : ℝ) (hx : x ∈ Icc 1 b) :
    T.r x ≤ comparison' T x := by
  have h := hasSum_le (fun n => kernel_le hx (T.ordinate n)) (T.zeros x hx)
    ((T.zeros b (right_mem_Icc.mpr b_ge)).mul_left (0.7/(x-1/2)))
  unfold comparison'
  linarith only [h,gamma_lip T hx]

theorem edge_integral (T : Trace F C d) (hd : 0 ≤ d) :
    -Real.log ‖F 1‖ ≤ -Real.log ‖F b‖ + (J-1/5)*C + J*T.r b + 0.02*d := by
  have e := compare_primitive T.logDerivative (comparison_deriv T) (comparison_bound T)
    (left_mem_Icc.mpr b_ge)
  have l : Real.log (b-1/2) - Real.log (1-1/2) = Real.log (7/5) := by
    rw [← Real.log_div (by norm_num [b]) (by norm_num)]
    norm_num [b]
  have h : comparison T b - comparison T 1 =
      J*(C+T.G b+T.r b)-(C+T.G b)*(1/5)+d/100 := by
    unfold comparison J
    rw [← l]
    unfold b
    ring
  rw [h] at e
  simp only [logAbs,Complex.ofReal_one] at e
  have hg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr J_bounds.1) T.gammaNonpos
  linarith only [e,hg,hd]

end Pollock.Edge
