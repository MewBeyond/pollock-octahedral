module

public import Pollock.LLS

/-! Evaluation of the exact archimedean terms of the Poisson estimates. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Finset

def shift := Real.eulerMascheroniConstant + Real.log (2*Real.pi)
def growth (X : ℕ) := 2*Real.log 2 / L X
def centralCost (X : ℕ) (u : ℝ) :=
  growth X*(u-shift) + (Real.pi^2/6)^2/(L X)^2
def edgeRate := 2*Real.log (40/39)/L 1600
def cost (D : ℕ) := centralCost 121 (L 14820/2) + centralCost 900 (L D) +
  edgeRate*(L 14820+L D)

theorem harmonic_lower : 5.878 ≤ (harmonic 200:ℝ) := by
  have e : 58780000 ≤ ∑ j ∈ range 200, (10000000/(j+1) : ℕ) := by decide +kernel
  have h (j : ℕ) : (↑(10000000/(j+1) : ℕ):ℝ)/10000000 ≤ (↑(j+1:ℕ):ℝ)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by norm_num) (by positivity),one_mul]
    exact_mod_cast Nat.div_mul_le_self 10000000 (j+1)
  unfold harmonic
  rw [Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  refine le_trans ?_ (sum_le_sum (s := range 200) (fun j _ => h j))
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← Nat.cast_sum]
  have g := Nat.cast_le (α := ℝ) |>.mpr e
  push_cast at g
  linarith only [g]

theorem gamma_lower : 0.574 ≤ Real.eulerMascheroniConstant := by
  have e := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 200
  rw [Real.eulerMascheroniSeq] at e
  have u := highLog (x := 201) (y := 1) (k := 5304) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  norm_num [L] at u
  rw [show ((200:ℕ):ℝ)+1 = 201 by norm_num] at e
  linarith only [harmonic_lower,u,e]

theorem shift_lower : 2.41 ≤ shift := by
  have e := Chandee.log_lo (x := 628) (y := 100) (k := 1837) (d := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at e
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 628/100)
    (show (628:ℝ)/100 ≤ 2*Real.pi by linarith [Real.pi_gt_d4])
  unfold shift
  linarith only [e,h,gamma_lower]

theorem bound_pi : (Real.pi^2/6)^2 ≤ 1.65^2 := by
  apply pow_le_pow_left₀ (by positivity)
  have e := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  linarith

theorem edge_rate : edgeRate ≤ 0.007 := by
  have l := lowLog (x := 1600) (y := 1) (k := 737) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  have h := Chandee.log_hi (x := 40) (y := 39) (k := 257) (d := 10000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at l h
  unfold edgeRate
  rw [div_le_iff₀ (by linarith : 0 < L 1600)]
  linarith

theorem level_log : L 14820 ≤ 9.61 := by
  have h := highLog (x := 14820) (y := 1) (k := 961) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num at h
  linarith

theorem base_bound : centralCost 121 (L 14820/2) ≤ 0.82 := by
  have a := lowLog (x := 121) (y := 1) (k := 479) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num at a
  have b : 4.79 ≤ L 121 := by linarith
  have c : 0 < L 121 := by linarith
  have d : 0 ≤ growth 121 := div_nonneg (by linarith [Real.log_two_gt_d9]) c.le
  have e : growth 121 ≤ 0.29 := by
    rw [growth,div_le_iff₀ c]
    linarith [Real.log_two_lt_d9]
  have f : L 14820/2-shift ≤ 2.395 := by linarith [level_log,shift_lower]
  have hv := div_le_div₀ (by positivity) bound_pi (by norm_num)
    (pow_le_pow_left₀ (by norm_num) b 2)
  unfold centralCost
  linarith only [mul_le_mul_of_nonneg_left f d,mul_le_mul_of_nonneg_right e
    (show (0:ℝ) ≤ 2.395 by norm_num),hv]

theorem twist_bound (D : ℕ) (hd : 0 < D) :
    centralCost 900 (L D) ≤ 0.204*L D - 0.43 := by
  have a := lowLog (x := 900) (y := 1) (k := 6802) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  have u := highLog (x := 900) (y := 1) (k := 6803) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  norm_num at a u
  have b : 6.8 ≤ L 900 := by linarith
  have c : 0 < L 900 := by linarith
  have d : 0.2035 ≤ growth 900 := by
    rw [growth,le_div_iff₀ c]
    linarith [Real.log_two_gt_d9]
  have e : growth 900 ≤ 0.204 := by
    rw [growth,div_le_iff₀ c]
    linarith [Real.log_two_lt_d9]
  have hv := div_le_div₀ (by positivity) bound_pi (by norm_num)
    (pow_le_pow_left₀ (by norm_num) b 2)
  unfold centralCost
  linarith only [mul_le_mul_of_nonneg_right e (Lnonneg hd),
    mul_le_mul d shift_lower (by norm_num) (by linarith),hv]

theorem total_cost (D : ℕ) (hd : 0 < D) : cost D ≤ 0.46+0.211*L D := by
  have a := mul_le_mul_of_nonneg_right edge_rate
    (add_nonneg (Lnonneg (by decide : 0 < 14820)) (Lnonneg hd))
  unfold cost
  linarith only [base_bound,twist_bound D hd,a,level_log]

end Pollock.Sharp
