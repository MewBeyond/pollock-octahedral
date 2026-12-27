module

public import Pollock.Even.Prime
public import Pollock.Sharp.Arch

/-! Gamma terms in the sum and the difference of two Dirichlet
    explicit formulas. The half-integers come from pairing the two parities. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

namespace Tent

def h : ℝ := 33/4000
theorem hpos : 0 < h := by norm_num [h]

def shift (j : ℕ) : ℝ := j + 1/2
def top (j : ℕ) := 1 - Real.exp (-(shift j*h))
def atZero (j : ℕ) := top j / (h*(shift j)^2)
def away (x : ℝ) (j : ℕ) :=
  (-1:ℝ)^j * Real.exp (-(shift j * Real.log x)) * (top j)^2 / (2*h*(shift j)^2)

theorem pos (j : ℕ) : 0 < shift j := by unfold shift; positivity

theorem interval (j : ℕ) : 0 ≤ top j ∧ top j ≤ 1 ∧ top j ≤ shift j*h := by
  have hh := mul_pos (pos j) hpos
  unfold top
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
    sub_le_self _ (Real.exp_pos _).le,by linarith only [Real.add_one_le_exp (-(shift j*h))]⟩

theorem initial : (∑ j ∈ range 129, atZero j) ≤ 7.5 := by
  have r : (∑ j ∈ range 129, 1 / ((j:ℚ) + 1/2)) ≤ 15/2 := by decide +kernel
  have s := Rat.cast_le (K := ℝ) |>.mpr r
  push_cast at s
  refine le_trans ?_ (s.trans (by norm_num))
  apply sum_le_sum
  intro j _
  change atZero j ≤ 1 / shift j
  have hj := pos j
  have hh := hpos
  rw [atZero,div_le_div_iff₀ (by positivity) hj]
  linarith only [mul_le_mul_of_nonneg_right (interval j).2.2 hj.le]

theorem tail (j : ℕ) :
    atZero (129+j) ≤ (1/h)*(1/(128+(j:ℝ)) - 1/(128+(↑(j+1:ℕ):ℝ))) := by
  have hh := hpos
  have hj := pos (129+j)
  refine le_trans (div_le_div_of_nonneg_right (interval (129+j)).2.1
    (show 0 ≤ h*(shift (129+j))^2 by positivity)) ?_
  push_cast
  field_simp
  unfold shift
  push_cast
  nlinarith

theorem central_bound {a : ℝ} (ha : HasSum atZero a) : a ≤ 8.5 := by
  apply le_of_tendsto ha.tendsto_sum_nat
  apply Filter.eventually_atTop.mpr
  refine ⟨129,?_⟩
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add]
  have t := sum_le_sum (s := range n) (fun j _ => tail j)
  rw [← Finset.mul_sum, sum_range_sub' (fun j : ℕ => 1/(128+(j:ℝ)))] at t
  have v : (1/h)*(1/(128+(↑(0:ℕ):ℝ)) - 1/(128+(n:ℝ))) ≤ 1 := by
    norm_num [h]
    linarith only [show 0 ≤ (128+(n:ℝ))⁻¹ by positivity]
  linarith only [initial,t,v]

theorem exponential {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    Real.exp (-(shift j*Real.log x)) ≤ (1/2:ℝ)^j := by
  have u := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx
  have v := Real.log_nonneg (by linarith : 1 ≤ x)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
    Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one]
  unfold shift
  linarith only [v,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) j)]

theorem off_bound {x b : ℝ} (hx : 2 ≤ x) (hb : HasSum (away x) b) : b ≤ h := by
  have s := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (h/2)
  have t : (1-(1/2:ℝ))⁻¹*(h/2) = h := by ring
  rw [t] at s
  refine hasSum_le (fun j => ?_) hb s
  have u := exponential hx j
  have v := pow_le_pow_left₀ (interval j).1 (interval j).2.2 2
  have a : (-1:ℝ)^j ≤ 1 := by simpa using le_abs_self ((-1:ℝ)^j)
  have hh := hpos
  have hj := pos j
  rw [away, div_le_iff₀ (by positivity)]
  have z := mul_le_mul_of_nonneg_left a (show 0 ≤ Real.exp (-(shift j*Real.log x))*(top j)^2 by positivity)
  have y := mul_le_mul u v (by positivity) (by positivity)
  linarith only [z,y]

end Tent

end Pollock.Moment
