module

public import Pollock.WeightGrid

/-! Correctness of the integer grid, including both directions of rounding. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

open Finset

def V (X n k : ℕ) : ℝ :=
  2*(1-2*z X n) / (k*Real.sqrt n*Real.exp (z X n))

def W (X p : ℕ) : ℝ :=
  ∑ r ∈ range 12, if p^(r+1) ≤ X then V X (p^(r+1)) (r+1) else 0

def total (X : ℕ) : ℝ :=
  ∑ p ∈ range (X+1), if 2 < p ∧ p.Prime then W X p else 0

theorem V_nonneg {X n : ℕ} (hx : 1 < X) (hn : 0 < n) (h : n ≤ X) (k : ℕ) :
    0 ≤ V X n k := by
  have hz : 0 ≤ 1-2*z X n := by linarith only [(z_bounds hx hn h).2]
  unfold V
  positivity

theorem W_nonneg {X p : ℕ} (hx : 1 < X) (hp : 0 < p) : 0 ≤ W X p := by
  refine sum_nonneg fun r _ => ?_
  split
  · exact V_nonneg hx (by positivity) (by assumption) _
  · exact le_rfl

theorem p5_pos (a : ℕ) {b : ℕ} (hb : 0 < b) : 0 < p5 a b := by
  unfold p5
  positivity

theorem V_upper_aux {a b X n k : ℕ} (hb : 0 < b) (ha : 2*a ≤ b)
    (hz : (a:ℝ)/b ≤ z X n) (hn : 0 < n) (hk : 0 < k) :
    V X n k ≤ (↑(240*b^4*(b-2*a)*scale^2 / (k*root n*p5 a b) + 1 : ℕ):ℝ)/scale := by
  let U := 240*b^4*(b-2*a)*scale^2 / (k*root n*p5 a b) + 1
  have hr := root_pos hn
  have hf := p5_pos a hb
  have hd := scale_pos
  have i : 240*b^4*(b-2*a)*scale^2 ≤ k*root n*p5 a b*U :=
    (Nat.lt_mul_div_succ _ (by positivity)).le
  have h : 240*(b:ℝ)^4*(b-2*(a:ℝ))*(scale:ℝ)^2 ≤ k*(root n:ℝ)*(p5 a b:ℝ)*U := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr i
    push_cast [Nat.cast_sub ha] at hh
    exact hh
  have he := (exp_lower (a := a) hb).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (by positivity))
  rw [V,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 120*(b:ℝ)^5*scale by positivity)
  have hq : (a:ℝ) ≤ z X n*b := (div_le_iff₀ (by positivity)).mp hz
  calc
    _ = 240*(b:ℝ)^4*(b-2*(z X n*b))*(scale:ℝ)^2 := by ring
    _ ≤ 240*(b:ℝ)^4*(b-2*(a:ℝ))*(scale:ℝ)^2 := by gcongr
    _ ≤ _ := h
    _ ≤ (k:ℝ)*(Real.sqrt n*scale)*(120*(b:ℝ)^5*Real.exp (z X n))*U := by
      have := (root_comparison n).1
      gcongr
    _ = _ := by change _ = _ * ((U:ℝ) * _); ring

theorem V_upper {X n k : ℕ} (hx : 1 < X) (hn : 0 < n) (h : n ≤ X) (hk : 0 < k) :
    V X n k ≤ (up X n k:ℝ)/scale := by
  have hz := z_low hx hn
  have hc := hz.trans (z_bounds hx hn h).2
  rw [div_le_iff₀ (by positivity)] at hc
  have e : bits n ≤ bits X+1 := by exact_mod_cast (by linarith : (bits n:ℝ) ≤ (bits X:ℝ)+1)
  exact V_upper_aux (a := bits n) (b := 2*(bits X+1)) (by omega) (by omega)
    (by push_cast; exact hz) hn hk

theorem V_lower_aux {a b X n k : ℕ} (hb : 0 < b) (ha : 2*a ≤ b)
    (hz : z X n ≤ (a:ℝ)/b) (hn : 0 < n) (hk : 0 < k) :
    (↑(1200*b^5*(b-2*a)*scale^2 / (k*(root n+1)*p6 a b) : ℕ):ℝ)/scale ≤ V X n k := by
  let U := 1200*b^5*(b-2*a)*scale^2 / (k*(root n+1)*p6 a b)
  have hd := scale_pos
  have i : k*(root n+1)*p6 a b*U ≤ 1200*b^5*(b-2*a)*scale^2 := Nat.mul_div_le ..
  have h : k*((root n:ℝ)+1)*(p6 a b:ℝ)*U ≤ 1200*(b:ℝ)^5*(b-2*(a:ℝ))*(scale:ℝ)^2 := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr i
    push_cast [Nat.cast_sub ha] at hh
    exact hh
  have he : 600*(b:ℝ)^6*Real.exp (z X n) ≤ (p6 a b:ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (by positivity)).trans (exp_upper hb ha)
  rw [V,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 600*(b:ℝ)^6*scale by positivity)
  have hq : z X n*b ≤ (a:ℝ) := (le_div_iff₀ (by positivity)).mp hz
  calc
    _ = (k:ℝ)*(Real.sqrt n*scale)*(600*(b:ℝ)^6*Real.exp (z X n))*U := by
      change _ * ((U:ℝ) * _) = _
      ring
    _ ≤ (k:ℝ)*((root n:ℝ)+1)*(p6 a b:ℝ)*U := by
      have := (root_comparison n).2
      gcongr
    _ ≤ _ := h
    _ ≤ 1200*(b:ℝ)^5*(b-2*(z X n*b))*(scale:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem V_lower {X n k : ℕ} (hx : 1 < X) (hn : 0 < n) (h : n ≤ X) (hk : 0 < k) :
    (down X n k:ℝ)/scale ≤ V X n k := by
  have hz := z_high hx hn
  have hb := bits_pos hx
  by_cases ha : 2*(bits n+1) ≤ 2*bits X
  · exact V_lower_aux (by omega) ha (by push_cast; exact hz) hn hk
  · have hh : down X n k = 0 := by
      simp [down,Nat.sub_eq_zero_of_le (le_of_not_ge ha)]
    rw [hh,Nat.cast_zero,zero_div]
    exact V_nonneg hx hn h _

end Pollock.Chandee
