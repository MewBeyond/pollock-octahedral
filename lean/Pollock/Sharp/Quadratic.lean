module

public import Pollock.Sharp.Weights

/-! The good-prime bound uses the same Euler roots in four L-functions.
    Convexity in the character value and a bounded quadratic maximization
    suffice. The signed estimates retain interval errors. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp

theorem quadratic {x a c : ℝ} (hc : 0 < c) :
    a*x-c*x^2 ≤ a^2/(4*c) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (a-2*c*x)]

theorem cap_bound {v c : ℚ} {r : ℝ} (hc : 0 ≤ (c:ℝ)) (hr : |r| ≤ 2) :
    (v:ℝ)*r-c*r^2 ≤ (cap v c:ℝ) := by
  unfold cap
  split
  next h =>
    have a : 4*(c:ℝ) ≤ |(v:ℝ)| := by exact_mod_cast h
    push_cast
    have b := le_abs_self ((v:ℝ)*r)
    rw [abs_mul] at b
    have g := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hr)
    have e := mul_nonneg hc (sq_nonneg (|r|-2))
    have f := congrArg (fun x : ℝ => (c:ℝ)*x) (sq_abs r)
    linarith only [b,g,e,f]
  next h =>
    have a : |(v:ℝ)| < 4*(c:ℝ) := by exact_mod_cast (lt_of_not_ge h)
    push_cast
    exact quadratic (by linarith [abs_nonneg (v:ℝ)])

theorem unramified {a b c : ℚ} {r u : ℝ} (hc : 0 ≤ (c:ℝ))
    (hr : |r| ≤ 2) (hu : |u| ≤ 1) :
    (a:ℝ)*r + b*(u*r) - c*(r^2-1+2*u) ≤ (unram a b c:ℝ) := by
  have h₁ := cap_bound (v := a-b) hc hr
  have h₂ := cap_bound (v := a+b) hc hr
  push_cast at h₁ h₂
  have f : (a:ℝ)*r - b*r - c*(r^2-3) ≤ (unram a b c:ℝ) := by
    unfold unram
    rw [Rat.cast_max]
    apply le_max_of_le_left
    push_cast
    linarith only [h₁]
  have g : (a:ℝ)*r + b*r - c*(r^2+1) ≤ (unram a b c:ℝ) := by
    unfold unram
    rw [Rat.cast_max]
    apply le_max_of_le_right
    push_cast
    linarith only [h₂]
  have t := abs_le.mp hu
  linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ 1-u by linarith),
    mul_le_mul_of_nonneg_left g (show 0 ≤ 1+u by linarith)]

theorem inc {a A b x y : ℝ} (h : a ≤ A) (e : A ≤ b) (k : x ≤ y) (hy : 0 ≤ y) :
    A*x ≤ a*x+(b-a)*y := by
  linarith only [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right e hy]

theorem dec {a A b x y : ℝ} (h : a ≤ A) (e : A ≤ b) (k : -x ≤ y) (hy : 0 ≤ y) :
    -(A*x) ≤ -(a*x)+(b-a)*y := by
  linarith only [inc h e k hy]

theorem Kernels.good_power (K : Kernels) {p k : ℕ} (hp : 1 < p) (hk : 0 < k)
    (hs : p^k < 1600) {r u : ℝ} (hr : |r| ≤ 2) (hu : |u| ≤ 1) :
    K.A 121 (p^k) k*r + K.A 900 (p^k) k*(u*r) - K.D (p^k) k*(r^2-1+2*u)
      ≤ (good p k:ℝ) := by
  have hn : 1 < p^k := one_lt_pow₀ hp hk.ne'
  have ⟨a,A⟩ := K.central hn hk 121
  have ⟨b,B⟩ := K.central hn hk 900
  have ⟨c,C⟩ := K.reciprocal (k := k) hn hs
  have v : u*r ≤ 2 := by
    have e := mul_le_mul hu hr (abs_nonneg _) (by norm_num)
    linarith only [e,show u*r ≤ |u| * |r| by rw [← abs_mul]; exact le_abs_self _]
  have w : -(r^2-1+2*u) ≤ 3 := by linarith [(abs_le.mp hu).1,sq_nonneg r]
  have e := unramified (a := lowA 121 (p^k) k) (b := lowA 900 (p^k) k)
    (lowD_nonneg (p^k) k) hr hu
  unfold good
  dsimp only
  push_cast
  linarith only [inc a A (abs_le.mp hr).2 (by norm_num),inc b B v (by norm_num),
    dec c C w (by norm_num),e]

end Pollock.Sharp
