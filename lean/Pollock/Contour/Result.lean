module

public import Pollock.Contour.Smoothed

/-! Drop the signed zero contribution before rounding. The first theorem
    retains the saving from the gamma shifts. The second places it in
    the coarser common budget used downstream. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee.Contour
open Poisson Real

def price (X q : ℕ) :=
  slope X*(log ((q:ℝ)/(2*π^2))-1) + 2*exp (-(1/2:ℝ))/(X*(L X)^2)

variable {X q : ℕ} {F : ℂ → ℂ} {c : Coeff}

theorem combine {Z P U B H C E l x : ℝ}
    (hl : 0 < l) (hx : 0 < x) (hz : 0 ≤ Z) (he : E ≤ 0.607)
    (h₁ : B ≤ U + 1/(2*l)*(C-1/2) - 1/(2*l)/2*Z)
    (h₂ : U + H/l ≤ P + (Z/(1/(2*l)) + 2/x)/l*E/l)
    (h₃ : Z ≤ C-1/2+H) :
    B ≤ P + (3/(4*l)*(2*C-1) + 2*E/(x*l^2)) := by
  have h₄ : (2*E - 5/4)*Z/l ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz) hl.le
  have h₅ := div_le_div_of_nonneg_right h₃ hl.le
  have e : P + (3/(4*l)*(2*C-1) + 2*E/(x*l^2)) + (2*E-5/4)*Z/l =
      (P+(Z/(1/(2*l)) + 2/x)/l*E/l) + (C-1/2+H)/l - Z/l - H/l +
      1/(2*l)*(C-1/2) - 1/(2*l)/2*Z := by
    field_simp
    ring
  linarith only [e,h₁,h₂,h₄,h₅]

theorem central (T : Formula q X F c) (g : CriticalLine F) (hq : 0 < q)
    (hx : 1 < X) (hl : 3 ≤ L X) (hu : X ≤ 4000) (hn : F (1/2) ≠ 0) :
    log ‖F (1/2)‖ ≤ polynomial c X + price X q := by
  obtain ⟨hp,he⟩ := scale hl
  have eq : zeros q F (a X) ≤ constant q-1/2 + realSlope F (a X) :=
    add_le_add_left (completion hq hp he) _
  have r := combine (Lpos hx) (show 0 < (X:ℝ) by exact_mod_cast Nat.zero_lt_of_lt hx)
    (total_nonneg T.spectrum T.regular g hp) exp_half
    (shift T.spectrum T.regular g hq hn hp he) (integrated T g hx hl hu) eq
  rw [show 2*constant q = log ((q:ℝ)/(2*π^2)) by unfold constant;ring] at r
  simpa only [price,slope,logAbs,along,Complex.ofReal_zero,add_zero] using r

theorem price_le (hx : 1 < X) (q : ℕ) : price X q ≤ conductor X q := by
  have hl := Lpos hx
  have ht : 1 ≤ (X:ℝ) := by exact_mod_cast Nat.one_le_of_lt hx
  have hs : sqrt X ≤ X := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by unfold slope; positivity)) ?_
  unfold error
  refine le_add_of_nonneg_of_le (by positivity) ?_
  gcongr
  norm_num

theorem estimate30 (T : Formula q 30 F c) (g : CriticalLine F)
    (hq : 0 < q) (hn : F (1/2) ≠ 0) :
    log ‖F (1/2)‖ ≤ polynomial c 30 + conductor 30 q :=
  (central T g hq (by decide) (by linarith [log_window30.1]) (by decide) hn).trans
    (by gcongr;exact price_le (by decide) q)

theorem estimate4000 (T : Formula q 4000 F c) (g : CriticalLine F)
    (hq : 0 < q) (hn : F (1/2) ≠ 0) :
    log ‖F (1/2)‖ ≤ polynomial c 4000 + conductor 4000 q :=
  (central T g hq (by decide) (by linarith [log_window4000.1]) (by decide) hn).trans
    (by gcongr;exact price_le (by decide) q)

end Pollock.Chandee.Contour
