module

public import Pollock.Arithmetic

/-! Transcendental comparisons reduced to integer powers. -/
@[expose] public section
noncomputable section
namespace Pollock

theorem eApprox : L 2718281 - L 1000000 ≤ 1 ∧ 1 ≤ L 2718282 - L 1000000 := by
  unfold L
  push_cast
  rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
  constructor
  · apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    linarith [Real.exp_one_gt_d9]
  · apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    linarith [Real.exp_one_lt_d9]

theorem lowLog {x y k n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : 2718282^k*y^n ≤ 1000000^k*x^n) : (k:ℝ) ≤ n*(L x-L y) := by
  have hv := Lmono (by positivity) h
  rw [Lmul (by positivity) (by positivity), Lmul (by positivity) (by positivity),
    Lpow,Lpow,Lpow,Lpow] at hv
  linarith only [hv, mul_le_mul_of_nonneg_left eApprox.2 (Nat.cast_nonneg (α := ℝ) k)]

theorem highLog {x y k n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : 1000000^k*x^n ≤ 2718281^k*y^n) : (n:ℝ)*(L x-L y) ≤ k := by
  have hv := Lmono (by positivity) h
  rw [Lmul (by positivity) (by positivity), Lmul (by positivity) (by positivity),
    Lpow,Lpow,Lpow,Lpow] at hv
  linarith only [hv, mul_le_mul_of_nonneg_left eApprox.1 (Nat.cast_nonneg (α := ℝ) k)]

theorem weighted_mono (a : ℕ) {u v w z u' v' w' z' : ℝ}
    (hu : u ≤ u') (hv : v ≤ v') (hw : w ≤ w') (hz : z ≤ z') :
    weighted a u v w z ≤ weighted a u' v' w' z' := by
  unfold weighted
  gcongr

@[simp] theorem L_one : L 1 = 0 := by simp [L]

theorem level_floor {m : ℕ} (q : Shape m) :
    weighted q.A 1.09 1.60 2.56 2.94 ≤ L q.A := by
  rw [L_A q]
  have h₁ := lowLog (x := 3) (y := 1) (k := 109) (n := 100) (by decide) (by decide) (by decide +kernel)
  have h₂ := lowLog (x := 5) (y := 1) (k := 160) (n := 100) (by decide) (by decide) (by decide +kernel)
  have h₃ := lowLog (x := 13) (y := 1) (k := 256) (n := 100) (by decide) (by decide) (by decide +kernel)
  have h₄ := lowLog (x := 19) (y := 1) (k := 294) (n := 100) (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂ h₃ h₄
  apply weighted_mono <;> linarith

theorem mass_ceiling (a : ℕ) : 2*L (H a) ≤ weighted a 1.39 2.20 3.90 3.22 := by
  rw [L_H]
  have h₁ := highLog (x := 2) (y := 1) (k := 139) (n := 200) (by decide) (by decide) (by decide +kernel)
  have h₂ := highLog (x := 3) (y := 1) (k := 220) (n := 200) (by decide) (by decide) (by decide +kernel)
  have h₃ := highLog (x := 7) (y := 1) (k := 390) (n := 200) (by decide) (by decide) (by decide +kernel)
  have h₄ := highLog (x := 5) (y := 1) (k := 322) (n := 200) (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂ h₃ h₄
  rw [show 2*weighted a (L 2) (L 3) (L 7) (L 5) =
    weighted a (2*L 2) (2*L 3) (2*L 7) (2*L 5) by unfold weighted; ring]
  apply weighted_mono <;> linarith

theorem discriminant_floor {m : ℕ} (q : Shape m) (hm : 10^40 ≤ m) :
    85.96 + 2*L q.A ≤ L (Delta q) + 2*L q.s := by
  rw [L_identity]
  have h₁ := lowLog (x := 10) (y := 1) (k := 921) (n := 400)
    (by decide) (by decide) (by decide +kernel)
  have h₂ := highLog (x := 3705) (y := 8) (k := 614) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  have h₃ := Lmono (by decide) hm
  rw [Lpow] at h₃
  norm_num at h₁ h₂ h₃
  linarith

theorem baseline_cap {m : ℕ} (q : Shape m) : 85.96 + 2*L q.A ≤ 131 := by
  have h := highLog (x := 3705) (y := 1) (k := 87) (n := 10)
    (by decide) (by decide) (by decide +kernel)
  have e := Lmono q.ap (Nat.le_of_dvd (by decide : 0 < 3705) (show q.A ∣ 3705 from
    ⟨q.g,by rw [mul_comm,q.level]⟩))
  norm_num at h
  linarith

end Pollock
