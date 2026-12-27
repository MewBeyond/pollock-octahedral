module

public import Pollock.Conductor
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The four odd local multipliers and the first unramified coefficient.
    No individual newform eigenvalues enter the endpoint estimates. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

open Finset

def rho (p : ℕ) := 2*Real.sqrt p/((p:ℝ)+1)

def charge (p : ℕ) : ℝ :=
  if p = 3 then 1.38 else if p = 5 then 1.32 else if p = 13 then 1.24 else 1.19

def saving (p : ℕ) : ℝ :=
  if p = 3 then 1.24 else if p = 5 then 0.77 else if p = 13 then 0.35 else 0.25

/-- u is half the first local power sum, and b the finite period multiplier. -/
def OddFactor (p : ℕ) (u b : ℝ) : Prop :=
  (-1 ≤ u ∧ u ≤ 1 ∧ b = 2/(1+rho p*u)) ∨
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ u = ε/(2*Real.sqrt p) ∧ b = 2*(1-ε/p)

theorem rho_bounds {p : ℕ} (hp : 1 < p) : 0 ≤ rho p ∧ rho p < 1 := by
  unfold rho
  refine ⟨by positivity, ?_⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp
  have e : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by simpa)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg p),sq_pos_of_ne_zero (sub_ne_zero.mpr e.ne')]

theorem log_left {p r k : ℕ} (hp : 1 < p) (hr : r < 10000)
    (h : 4*10000^2*p ≤ (p+1)^2*r^2)
    (he : 1000000^k*20000^1000 ≤ 2718281^k*(10000-r)^1000) :
    Real.log (2/(1-rho p)) ≤ (k:ℝ)/1000 := by
  have hsq : 4*10000^2*(p:ℝ) ≤ ((p:ℝ)+1)^2*(r:ℝ)^2 := by exact_mod_cast h
  have e : rho p ≤ (r:ℝ)/10000 := by
    unfold rho
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow]
    linarith only [hsq]
  have he' := log_hi (x := 20000) (y := 10000-r) (k := k) (d := 1000)
    (by decide) (by omega) (by decide) he
  have hrr : (r:ℝ) < 10000 := by exact_mod_cast hr
  push_cast [Nat.cast_sub hr.le] at he'
  refine le_trans (Real.log_le_log ?_ ?_) he'
  · have hpos := sub_pos.mpr (rho_bounds hp).2
    positivity
  · rw [div_le_div_iff₀ (sub_pos.mpr (rho_bounds hp).2) (sub_pos.mpr hrr)]
    linarith only [e]

theorem left_end (p : ℕ) (hp : p ∈ ({3,5,13,19} : Finset ℕ)) :
    Real.log (2/(1-rho p)) - 2*V 30 p 1 ≤ charge p := by
  obtain ⟨h₃,h₅,h₁,h₉⟩ := leading_terms
  fin_cases hp
  · have e := log_left (p := 3) (r := 8661) (k := 2710)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    norm_num [charge] at e ⊢
    linarith only [e,h₃]
  · have e := log_left (p := 5) (r := 7454) (k := 2062)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    norm_num [charge] at e ⊢
    linarith only [e,h₅]
  · have e := log_left (p := 13) (r := 5151) (k := 1427)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    norm_num [charge] at e ⊢
    linarith only [e,h₁]
  · have e := log_left (p := 19) (r := 4360) (k := 1269)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    norm_num [charge] at e ⊢
    linarith only [e,h₉]

theorem chord {r u v c : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hl : -1 ≤ u)
    (hu : u ≤ 1) (h : Real.log (2/(1-r))-2*v ≤ c) (hc : 1 ≤ c) :
    Real.log (2/(1+r*u))+(u-1)*v ≤ c := by
  have e : 0 < 1+r*u := by nlinarith only [hr',mul_le_mul_of_nonneg_left hl hr]
  have l : 0 < 1-r := sub_pos.mpr hr'
  have t : 0 < 1+r := by linarith only [hr]
  have a : 0 ≤ (1-u)/2 := by linarith
  have b : 0 ≤ (1+u)/2 := by linarith
  have g := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr l) (Set.mem_Ioi.mpr t) a b (by ring)
  simp only [smul_eq_mul] at g
  rw [show (1-u)/2*(1-r)+(1+u)/2*(1+r) = 1+r*u by ring] at g
  rw [Real.log_div (by norm_num) l.ne'] at h
  rw [Real.log_div (by norm_num) e.ne']
  have j : Real.log 2 - Real.log (1+r) ≤ c := by
    linarith only [Real.log_two_lt_d9,Real.log_nonneg (by linarith : 1 ≤ 1+r),hc]
  linarith only [g,mul_le_mul_of_nonneg_left h a,mul_le_mul_of_nonneg_left j b]

theorem correction {p : ℕ} {u b : ℝ} (h : p ∈ ({3,5,13,19} : Finset ℕ))
    (e : OddFactor p u b) (hu : u ≤ 1) :
    Real.log b + (u-1)*V 30 p 1 ≤ charge p := by
  have hp : 3 ≤ p := by fin_cases h <;> decide
  have hc : 1 ≤ charge p := by unfold charge; split_ifs <;> norm_num
  rcases e with ⟨hu',hu'',rfl⟩ | ⟨ε,hε,_,rfl⟩
  · have r := rho_bounds (by omega : 1 < p)
    exact chord r.1 r.2 hu' hu'' (left_end p h) hc
  · have hq : (3:ℝ) ≤ p := by exact_mod_cast hp
    have ht : (0:ℝ) < p := by linarith
    have ha : 0 < 2*(1-ε/p) ∧ 2*(1-ε/p) ≤ 8/3 := by
      rcases hε with rfl | rfl <;> constructor <;> field_simp <;> linarith
    have hj : Real.log (2*(1-ε/p)) ≤ 1 := by
      apply (Real.log_le_iff_le_exp ha.1).mpr
      linarith only [ha.2,Real.exp_one_gt_d9]
    have hh : p ≤ 30 := by fin_cases h <;> decide
    have hv := V_nonneg (by decide : 1 < 30) (by omega : 0 < p) hh 1
    linarith only [hj,hc,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hv]

end Pollock.Chandee
