module

public import Pollock.Sharp.Grid

/-! The beta integrals are normalized to lie between zero and one. The
    elementary recurrence and the bounds are the only properties required.
    The edge evaluator keeps a remainder after the first two terms. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp

structure Kernels where
  B : ℝ → ℕ → ℝ
  bounds : ∀ t, 0 < t → ∀ j, 0 ≤ B t j ∧ B t j ≤ 1
  step : ∀ t, 0 < t → ∀ j, B t j = (1+(j+1:ℕ)/(t+(j+1:ℕ))*B t (j+1))/2
  E : ℕ → ℝ → ℝ
  tail : ∀ n : ℕ, 0 < n → n ≤ 1600 → ∀ z, 0 < z → z ≤ 1 → 0 ≤ E n z ∧ E n z ≤ 4

theorem beta_nonneg {t w : ℚ} (ht : 0 ≤ t) (hw : 0 ≤ w) (j m : ℕ) :
    0 ≤ beta t w j m := by
  induction m generalizing j with
  | zero => exact hw
  | succ m ih =>
    rw [beta]
    have h := ih (j+1)
    positivity

theorem Kernels.lowerB (K : Kernels) {t : ℝ} {u : ℚ} (ht : 0 < t) (hu : t ≤ u)
    (j m : ℕ) : (beta u 0 j m:ℝ) ≤ K.B t j := by
  have un : 0 ≤ u := Rat.cast_nonneg.mp (ht.le.trans hu)
  induction m generalizing j with
  | zero => simpa [beta] using (K.bounds t ht j).1
  | succ m ih =>
    rw [K.step t ht j,beta]
    push_cast
    have hn := Rat.cast_nonneg (K := ℝ) |>.mpr (beta_nonneg un (le_refl 0) (j+1) m)
    gcongr
    exact ih (j+1)

theorem Kernels.upperB (K : Kernels) {t : ℝ} {u : ℚ} (ht : 0 < t)
    (hu : (u:ℝ) ≤ t) (hn : 0 ≤ u) (j m : ℕ) : K.B t j ≤ (beta u 1 j m:ℝ) := by
  induction m generalizing j with
  | zero => simpa [beta] using (K.bounds t ht j).2
  | succ m ih =>
    rw [K.step t ht j,beta]
    push_cast
    have hv := (K.bounds t ht (j+1)).1
    have hp : (0:ℝ) ≤ u := Rat.cast_nonneg.mpr hn
    gcongr
    exact ih (j+1)

def unitRatio (X n : ℕ) := L n/L X

theorem lower_nonneg (X n : ℕ) : 0 ≤ lower X n := by unfold lower; positivity

theorem upper_le (X n : ℕ) : upper X n ≤ 1 := min_le_left _ _

theorem interval {n X : ℕ} (hn : 1 < n) (hx : n < X) :
    (lower X n:ℝ) ≤ unitRatio X n ∧ unitRatio X n ≤ (upper X n:ℝ) ∧
    0 < unitRatio X n ∧ unitRatio X n ≤ 1 := by
  have h := hn.trans hx
  have t := Chandee.Lpos h
  have a := Chandee.z_low h (by omega : 0 < n)
  have b := Chandee.z_high h (by omega : 0 < n)
  have c := Lmono (by omega : 0 < n) hx.le
  have e : unitRatio X n ≤ 1 := (div_le_one t).mpr c
  unfold lower upper
  push_cast
  refine ⟨?_,le_min e ?_,div_pos (Chandee.Lpos hn) t,e⟩
  · unfold Chandee.z at a
    unfold unitRatio
    rw [show 2*L X = L X * 2 by ring,show 2*((Chandee.bits X:ℝ)+1) =
      ((Chandee.bits X:ℝ)+1)*2 by ring,← div_div,← div_div] at a
    linarith
  · unfold Chandee.z at b
    unfold unitRatio
    rw [show 2*L X = L X * 2 by ring,show 2*(Chandee.bits X:ℝ) =
      (Chandee.bits X:ℝ)*2 by ring,← div_div,← div_div] at b
    linarith

def Kernels.kernel (K : Kernels) (z : ℝ) :=
  (1-z)*(K.B z 0+z/(2-z)*K.B (2-z) 0)

theorem Kernels.lower_core (K : Kernels) {z : ℝ} {a b : ℚ}
    (a0 : 0 ≤ a) (al : (a:ℝ) ≤ z) (bu : z ≤ b) (b1 : b ≤ 1) (zp : 0 < z) :
    (core a b 0:ℝ) ≤ K.kernel z := by
  have ap : (0:ℝ) ≤ a := Rat.cast_nonneg.mpr a0
  have bh : (b:ℝ) ≤ 1 := by exact_mod_cast b1
  have t : 0 < 2-z := by linarith
  have h₁ := K.lowerB zp bu 0 12
  have h₂ := K.lowerB (u := 2-a) t (by push_cast; linarith) 0 12
  have h₃ : 0 ≤ (beta b 0 0 12:ℝ) := Rat.cast_nonneg.mpr
    (beta_nonneg (Rat.cast_nonneg.mp (zp.le.trans bu)) le_rfl _ _)
  have h₄ : 0 ≤ (beta (2-a) 0 0 12:ℝ) := Rat.cast_nonneg.mpr
    (beta_nonneg (by exact_mod_cast (show 0 ≤ (2:ℝ)-a by linarith)) le_rfl _ _)
  unfold core kernel
  push_cast at *
  have ha : 0 < 2-(a:ℝ) := by linarith
  have hb : 0 ≤ 1-z := by linarith
  have hc := (K.bounds z zp 0).1
  have hd := (K.bounds (2-z) t 0).1
  gcongr

theorem Kernels.upper_core (K : Kernels) {z : ℝ} {a b : ℚ}
    (a0 : 0 ≤ a) (al : (a:ℝ) ≤ z) (bu : z ≤ b) (b1 : b ≤ 1) (zp : 0 < z) :
    K.kernel z ≤ (core b a 1:ℝ) := by
  have ap : (0:ℝ) ≤ a := Rat.cast_nonneg.mpr a0
  have bh : (b:ℝ) ≤ 1 := by exact_mod_cast b1
  have t : 0 < 2-z := by linarith
  have h₁ := K.upperB zp al a0 0 12
  have h₂ := K.upperB (u := 2-b) t (by push_cast; linarith) (by linarith) 0 12
  have h₃ := (K.bounds z zp 0).1
  have h₄ := (K.bounds (2-z) t 0).1
  have h₅ := h₃.trans h₁
  have h₆ := h₄.trans h₂
  unfold core kernel
  push_cast at *
  have ha : 0 < 2-(b:ℝ) := by linarith
  have hb : 0 ≤ 1-z := by linarith
  have hc : 0 ≤ 1-(a:ℝ) := by linarith
  have hd : (0:ℝ) ≤ b := zp.le.trans bu
  gcongr

end Pollock.Sharp
