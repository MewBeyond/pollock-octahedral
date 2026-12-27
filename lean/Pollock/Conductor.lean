module

public import Pollock.Weights
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The conductor and archimedean terms of Chandee's logarithmic inequality.
    Conductors in this module are arithmetic conductors. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

theorem log_hi {x y k d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (h : 1000000^k*x^d ≤ 2718281^k*y^d) :
    Real.log ((x:ℝ)/y) ≤ (k:ℝ)/d := by
  rw [Real.log_div (by positivity) (by positivity),le_div_iff₀' (by positivity)]
  exact highLog hx hy h

theorem log_lo {x y k d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (h : 2718282^k*y^d ≤ 1000000^k*x^d) :
    (k:ℝ)/d ≤ Real.log ((x:ℝ)/y) := by
  rw [Real.log_div (by positivity) (by positivity),div_le_iff₀' (by positivity)]
  exact lowLog hx hy h

theorem log_window30 : 3.401 ≤ L 30 ∧ L 30 ≤ 3.402 := by
  have h₁ := lowLog (x := 30) (y := 1) (k := 3401) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  have h₂ := highLog (x := 30) (y := 1) (k := 3402) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂
  constructor <;> linarith

theorem log_window4000 : 8.294 ≤ L 4000 ∧ L 4000 ≤ 8.295 := by
  have h₁ := lowLog (x := 4000) (y := 1) (k := 8294) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  have h₂ := highLog (x := 4000) (y := 1) (k := 8295) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂
  constructor <;> linarith

theorem arch_log : Real.log (2/Real.pi^2) ≤ -1.59 := by
  have h := log_lo (x := 493) (y := 100) (k := 159) (d := 100)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have he : (493:ℝ)/100 ≤ Real.pi^2/2 := by nlinarith [Real.pi_gt_d4]
  have e := Real.log_le_log (by norm_num) he
  norm_num at h
  rw [show 2/Real.pi^2 = (Real.pi^2/2)⁻¹ by field_simp,Real.log_inv]
  linarith only [h,e]

theorem exp_half : Real.exp (-(1/2:ℝ)) ≤ 0.607 := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith

def slope (X : ℕ) := 3/(4*L X)

def error (X : ℕ) := 3/(2*(L X)^2) + 8*Real.exp (-(1/2:ℝ))/(Real.sqrt X*(L X)^2)

def conductor (X q : ℕ) := slope X*Real.log ((q:ℝ)/(2*Real.pi^2)) + error X

def rest (X : ℕ) := slope X*Real.log (2/Real.pi^2) + error X

theorem rest_le {X : ℕ} {l u r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (h : l ≤ L X) (h' : L X ≤ u) (e : r ≤ Real.sqrt X) :
    rest X ≤ -(3*1.59)/(4*u) + (3/(2*l^2)+8*0.607/(r*l^2)) := by
  have hp := hl.trans_le h
  unfold rest slope error
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · refine le_trans (mul_le_mul_of_nonneg_left arch_log (by positivity)) ?_
    rw [div_mul_eq_mul_div, mul_neg,neg_div,neg_div, neg_le_neg_iff]
    gcongr
  · gcongr
  · gcongr
    exact exp_half

theorem rest30 : rest 30 ≤ -0.14 := by
  have e : 5.47 ≤ Real.sqrt (30:ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine (rest_le (r := 5.47) (by norm_num) (by norm_num) log_window30.1 log_window30.2
    (by push_cast; exact e)).trans ?_
  norm_num

theorem rest4000 : rest 4000 ≤ -0.1194 := by
  have e : 63.24 ≤ Real.sqrt (4000:ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine (rest_le (l := 8.294) (r := 63.24) (by norm_num) (by norm_num)
    log_window4000.1 log_window4000.2 (by push_cast; exact e)).trans ?_
  norm_num

theorem conductor_bound {A X q d : ℕ} (hx : 1 < X) (ha : 0 < A)
    (hd : 0 < d) (hq : 0 < q) (h : q ≤ 4*A*d^2) :
    conductor X q ≤ rest X + slope X*L A + 2*slope X*L d := by
  have he : Real.log ((q:ℝ)/(2*Real.pi^2)) ≤
      Real.log (2/Real.pi^2) + L A + 2*L d := by
    have e : (q:ℝ) ≤ 4*A*(d:ℝ)^2 := by exact_mod_cast h
    apply le_trans (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right e (by positivity)))
    unfold L
    rw [show 4*(A:ℝ)*d^2/(2*Real.pi^2) = 2/Real.pi^2*(A:ℝ)*d^2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    norm_num
  have hx' := Lpos hx
  have es : 0 ≤ slope X := by unfold slope; positivity
  unfold conductor rest
  linarith only [mul_le_mul_of_nonneg_left he es]

theorem untwisted_part {A q : ℕ} (ha : 0 < A) (hq : 0 < q) (h : q ≤ 4*A) :
    total 30 + 0.5 + conductor 30 q ≤ 2.07 + 0.221*L A := by
  have hs : slope 30 ≤ 0.221 := by
    unfold slope
    have hp := Lpos (by decide : 1 < 30)
    rw [div_le_iff₀ (by positivity)]
    linarith only [log_window30.1]
  have c := conductor_bound (X := 30) (d := 1) (by decide) ha
    (by decide) hq (by simpa using h)
  simp only [L_one,mul_zero] at c
  linarith only [c,rest30,sum30,mul_le_mul_of_nonneg_right hs (Lnonneg ha)]

theorem twisted_part {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (h : q ≤ d^2) :
    total 4000 + conductor 4000 q ≤ 9.52 + 0.181*L d := by
  have hs : slope 4000 ≤ 0.0905 := by
    unfold slope
    have hp := Lpos (by decide : 1 < 4000)
    rw [div_le_iff₀ (by positivity)]
    linarith only [log_window4000.1]
  have c := conductor_bound (X := 4000) (A := 1) (by decide) (by decide) hd hq
    (by simpa using (show q ≤ 4*d^2 from by omega))
  rw [L_one, mul_zero] at c
  linarith only [c,rest4000,sum4000,mul_le_mul_of_nonneg_right hs (Lnonneg hd)]

end Pollock.Chandee
