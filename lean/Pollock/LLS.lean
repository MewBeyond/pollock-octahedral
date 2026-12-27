module

public import Pollock.Conductor
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Explicit conversion of the Lamzouri--Li--Soundararajan reciprocal
    inequality (Theorem 1.5) into the logarithmic bound used by the packet. -/
@[expose] public section
noncomputable section
namespace Pollock.LLS

open Finset

theorem harmonic_bound : (harmonic 200:ℝ) ≤ 5.878145 := by
  have e : ∑ j ∈ range 200, (1000000/(j+1) + 1 : ℕ) = 5878145 := by decide +kernel
  have h (j : ℕ) : ((↑(j+1:ℕ):ℝ))⁻¹ ≤ (↑(1000000/(j+1) + 1 : ℕ):ℝ)/1000000 := by
    have i := Nat.lt_mul_div_succ 1000000 (Nat.succ_pos j)
    rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact le_of_lt (by exact_mod_cast i)
  unfold harmonic
  rw [Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  refine (sum_le_sum (s := range 200) (fun j _ => h j)).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← Nat.cast_sum,e]
  norm_num

theorem gamma_bound : Real.eulerMascheroniConstant ≤ 0.581 := by
  have e := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 200
  rw [Real.eulerMascheroniSeq',ite_eq_right (by decide : (200:ℕ) ≠ 0)] at e
  have i := lowLog (x := 200) (y := 1) (k := 5298) (n := 1000)
      (by decide) (by decide) (by decide +kernel)
  norm_num at i
  unfold L at i
  linarith only [harmonic_bound,e,i]

def coefficient := 12*Real.exp Real.eulerMascheroniConstant/Real.pi^2

theorem leading : coefficient ≤ 2.18 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.581)
      (by norm_num) (show 0 < 5 by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  have e := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2
  unfold coefficient
  rw [div_le_iff₀ (by positivity)]
  linarith only [Real.exp_le_exp.mpr gamma_bound,h,e]

def rhs (y : ℝ) := coefficient*
  (Real.log y-Real.log 2+1/2+1/Real.log y+14*Real.log y/y)

theorem tangent {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Real.log y ≤ Real.log a+(y-a)/a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy ha)
  rw [Real.log_div hy.ne' ha.ne'] at h
  rw [sub_div,div_self ha.ne']
  linarith

theorem decreasing {a y : ℝ} (ha : 0 < a) (hla : 1 ≤ Real.log a) (hy : a ≤ y) :
    14*Real.log y/y ≤ 14*Real.log a/a := by
  have hy' := ha.trans_le hy
  have t := tangent ha hy'
  have t' : (Real.log y-Real.log a)*a ≤ y-a := (le_div_iff₀ ha).mp (by linarith)
  rw [div_le_div_iff₀ hy' ha]
  linarith only [t',mul_le_mul_of_nonneg_right hla (sub_nonneg.mpr hy)]

theorem segment {a y l u v : ℝ} (ha : 0 < a) (hy : a ≤ y)
    (hl : 1 ≤ l) (hl' : l ≤ Real.log a) (hu : Real.log a ≤ u) (hv : Real.log y ≤ v) :
    rhs y ≤ 2.18*(v-0.19+1/l+14*u/a) := by
  have e := hl.trans hl'
  have e' := Real.log_le_log ha hy
  have h := (decreasing ha e hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) ha.le)
  have i : 1/Real.log y ≤ 1/l := by gcongr; linarith
  have h' : 0 ≤ v-0.19+1/l+14*u/a := by
    have hp : 0 < l := by linarith
    have hu' : 0 < u := by linarith
    exact add_nonneg (add_nonneg (by linarith) (by positivity)) (by positivity)
  unfold rhs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right leading h')
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ coefficient by unfold coefficient; positivity)
  linarith only [h,i,hv,Real.log_two_gt_d9]

theorem window {n a b : ℕ} (h : 0 < n)
    (hl : 2718282^a*1^100 ≤ 1000000^a*n^100)
    (hu : 1000000^b*n^100 ≤ 2718281^b*1^100) :
    (a:ℝ)/100 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ (b:ℝ)/100 := by
  have e := lowLog h (by decide) hl
  have f := highLog h (by decide) hu
  norm_num at e f
  unfold L at e f
  constructor <;> linarith

theorem w23 : 3.13 ≤ Real.log 23 ∧ Real.log 23 ≤ 3.14 := by
  have h := window (n := 23) (a := 313) (b := 314)
    (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h
  constructor <;> linarith

theorem w40 : 3.68 ≤ Real.log 40 ∧ Real.log 40 ≤ 3.69 := by
  have h := window (n := 40) (a := 368) (b := 369)
    (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h
  constructor <;> linarith

theorem w70 : 4.24 ≤ Real.log 70 ∧ Real.log 70 ≤ 4.25 := by
  have h := window (n := 70) (a := 424) (b := 425)
    (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h
  constructor <;> linarith

theorem w131 : 4.87 ≤ Real.log 131 ∧ Real.log 131 ≤ 4.88 := by
  have h := window (n := 131) (a := 487) (b := 488)
    (by decide) (by decide +kernel) (by decide +kernel)
  norm_num at h
  constructor <;> linarith

theorem linear {y : ℝ} (hy : 23 ≤ y) : rhs y ≤ 13 + 0.02*max 0 (y-131) := by
  have h0 := le_max_left 0 (y-131)
  have yp : 0 < y := by linarith
  by_cases h : y ≤ 40
  · have e := segment (by norm_num) hy (by norm_num) w23.1 w23.2
      ((Real.log_le_log yp h).trans w40.2)
    linarith
  by_cases h' : y ≤ 70
  · have e := segment (by norm_num) (le_of_not_ge h) (by norm_num) w40.1 w40.2
      ((Real.log_le_log yp h').trans w70.2)
    linarith
  by_cases h'' : y ≤ 131
  · have e := segment (by norm_num) (le_of_not_ge h') (by norm_num) w70.1 w70.2
      ((Real.log_le_log yp h'').trans w131.2)
    linarith
  · have e := segment (by norm_num) (le_of_not_ge h'') (by norm_num) w131.1 w131.2
      ((tangent (show (0:ℝ) < 131 by norm_num) yp).trans (add_le_add_left w131.2 _))
    linarith only [e,le_max_right 0 (y-131),h0]

theorem log_thirteen : Real.log 13 ≤ 2.57 := by
  have h := highLog (x := 13) (y := 1) (k := 257) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num [L] at h
  linarith

theorem logarithmic {D : ℕ} {v : ℝ} (hD : 10^10 ≤ D) (hv : 0 < v)
    (e : v⁻¹ ≤ rhs (L D)) :
    -2*Real.log v ≤ 5.14+0.004*max 0 (L D-131) := by
  have h : 23 ≤ L D := by
    apply le_trans _ (Lmono (by decide) hD)
    have i := lowLog (x := 10) (y := 1) (k := 23) (n := 10)
      (by decide) (by decide) (by decide +kernel)
    rw [Lpow]
    norm_num at i ⊢
    exact i
  have l := (Real.log_le_log (by positivity) (e.trans (linear h))).trans
    (tangent (by norm_num : (0:ℝ) < 13) (by positivity))
  rw [Real.log_inv] at l
  linarith only [l,log_thirteen,le_max_left 0 (L D-131)]

end Pollock.LLS
