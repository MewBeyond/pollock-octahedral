module

public import Pollock.Sharp.Quadratic
public import Pollock.JointLocal

/-! Logarithmic bounds on the bad prime multipliers. The Steinberg
    multiplier is also bounded by the spherical expression at its trace. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Chandee (rho rho_bounds OddFactor exceptional)

def den (p : ℕ) (x : ℝ) := 1+rho p*(x/2)
def localLog (p : ℕ) (x : ℝ) := Real.log (2/den p x)

theorem den_pos {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : -2 ≤ x) : 0 < den p x := by
  obtain ⟨a,b⟩ := rho_bounds hp
  unfold den
  linarith only [b,mul_le_mul_of_nonneg_left hx a]

theorem comparison {p : ℕ} (hp : 1 < p) {u b : ℝ} (h : OddFactor p u b) :
    Real.log b ≤ localLog p (2*u) := by
  unfold localLog den
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rcases h with ⟨_,_,rfl⟩ | ⟨ε,hε,rfl,rfl⟩
  · exact le_rfl
  have pp : (1:ℝ) < p := by exact_mod_cast hp
  have hn : (0:ℝ) < p := by linarith
  have hs : 0 < Real.sqrt p := by positivity
  have e : rho p * (ε/(2*Real.sqrt p)) = ε/((p:ℝ)+1) := by
    unfold rho
    field_simp
  rw [e]
  apply Real.log_le_log
  · have : ε/(p:ℝ) < 1 := by
      rw [div_lt_iff₀ hn]
      rcases hε with rfl|rfl <;> linarith
    linarith
  · have h' : -1 < ε/((p:ℝ)+1) := by
      rw [lt_div_iff₀ (by positivity)]
      rcases hε with rfl|rfl <;> linarith
    rw [le_div_iff₀ (by linarith)]
    rcases hε with rfl|rfl <;> field_simp <;> nlinarith

theorem mid_log {p r k : ℕ} (hp : 1 < p) (hr : r < 10000)
    (h : 4*10000^2*p ≤ (p+1)^2*r^2)
    (he : 1000000^k*40000^1000 ≤ 2718281^k*(20000-r)^1000) :
    localLog p (-1) ≤ (k:ℝ)/1000 := by
  have hsq : 4*10000^2*(p:ℝ) ≤ ((p:ℝ)+1)^2*(r:ℝ)^2 := by exact_mod_cast h
  have e : rho p ≤ (r:ℝ)/10000 := by
    unfold rho
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow]
    linarith only [hsq]
  have hl : r < 20000 := by omega
  have he' := Chandee.log_hi (x := 40000) (y := 20000-r) (k := k) (d := 1000)
    (by decide) (by omega) (by decide) he
  have hrr : (r:ℝ) < 20000 := by exact_mod_cast hl
  push_cast [Nat.cast_sub hl.le] at he'
  have hd := den_pos hp (show (-2:ℝ) ≤ -1 by norm_num)
  refine le_trans (Real.log_le_log (by positivity : 0 < 2/den p (-1)) ?_) he'
  rw [div_le_div_iff₀ hd (sub_pos.mpr hrr)]
  unfold den
  linarith only [e]

theorem log_ends {p : ℕ} (hp : p ∈ exceptional) :
    localLog p (-2) ≤ l2 p ∧ localLog p (-1) ≤ l1 p ∧
    localLog p 0 ≤ l0 ∧ localLog p 2 ≤ lr := by
  have e := Chandee.right_end hp
  have s : Real.log 2 ≤ 0.694 := by linarith only [Real.log_two_lt_d9]
  have h : localLog p (-2) = Real.log (2/(1-rho p)) := by
    unfold localLog den
    congr 2
    ring
  rw [h]
  refine ⟨?_,?_,by norm_num [localLog,den,l0]; linarith,by norm_num [localLog,den,lr]; linarith⟩
  · fin_cases hp
    · have e' := Chandee.log_left (p := 3) (r := 8661) (k := 2710)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l2] using e'
    · have e' := Chandee.log_left (p := 5) (r := 7454) (k := 2070)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l2] using e'
    · have e' := Chandee.log_left (p := 13) (r := 5151) (k := 1420)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l2] using e'
    · have e' := Chandee.log_left (p := 19) (r := 4360) (k := 1270)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l2] using e'
  · fin_cases hp
    · have e' := mid_log (p := 3) (r := 8661) (k := 1265)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l1] using e'
    · have e' := mid_log (p := 5) (r := 7454) (k := 1165)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l1] using e'
    · have e' := mid_log (p := 13) (r := 5151) (k := 995)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l1] using e'
    · have e' := mid_log (p := 19) (r := 4360) (k := 945)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simpa [l1] using e'

end Pollock.Sharp
