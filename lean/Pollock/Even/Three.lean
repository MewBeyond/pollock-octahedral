module

public import Pollock.Even.Pair

/-! A tangent to the second prime power and a chord at the first one. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Sharp

def poly (n k : ℕ) (x : ℝ) := (lowA 121 n k:ℝ)*x-lowD n k*(x^2-1)

theorem tangent_bound {x : ℝ} {u v f g l : ℚ} (hc : 0 < coeff l)
    (hu : -2 ≤ u) (h : u < v) (hx : (u:ℝ) ≤ x) (hy : x ≤ v)
    (hf : localLog 3 u ≤ f) (hg : localLog 3 v ≤ g) :
    localLog 3 x + poly 3 1 x + poly 9 2 (x^2-2) ≤ (tangent u v f g l:ℝ) := by
  have t := one_chord (a := lowA 121 3 1) (by decide : 1 < 3)
    (Rat.cast_pos.mpr hc) hu h hx hy hf hg
  have a := mul_nonneg (lowD_nonneg 9 2) (sq_nonneg (x^2-2-(l:ℝ)))
  unfold tangent poly
  rw [Rat.cast_sub,Rat.cast_add]
  generalize chordMax u v f g (lowA 121 3 1) (coeff l) = v₀ at t ⊢
  unfold coeff offset at *
  push_cast at t ⊢
  linarith only [t,a]

theorem left_three : localLog 3 (-2) ≤ 2704/1000 := by
  have g := Chandee.log_left (p := 3) (r := 8661) (k := 2704)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rw [show localLog 3 (-2) = Real.log (2/(1-Chandee.rho 3)) by
    unfold localLog den; congr 2; ring]
  exact g

theorem inner_three : localLog 3 (-7/4) ≤ 2112/1000 := by
  have h : Chandee.rho 3 ≤ 8661/10000 := by
    unfold Chandee.rho
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have e := Chandee.log_hi (x := 160000) (y := 19373) (k := 2112) (d := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  push_cast at e
  have hd := den_pos (by decide : 1 < 3) (show (-2:ℝ) ≤ -7/4 by norm_num)
  refine le_trans (Real.log_le_log (by positivity : 0 < 2/den 3 (-7/4)) ?_) e
  rw [div_le_div_iff₀ hd (by norm_num)]
  unfold den
  linarith only [h]

theorem three_bound {x : ℝ} (hr : |x| ≤ 2) :
    localLog 3 x + poly 3 1 x + poly 9 2 (x^2-2) ≤ (envelope:ℝ) := by
  obtain ⟨_,_,a,a',b,c,_⟩ := extra_grid
  obtain ⟨_,d,m,s⟩ := log_ends (by decide : 3 ∈ Chandee.exceptional)
  have e := left_three
  have e' := inner_three
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  unfold envelope
  rw [Rat.cast_max,Rat.cast_max,Rat.cast_max]
  rcases le_total x (-7/4) with v|v
  · apply le_max_of_le_left
    apply tangent_bound a (by norm_num) (by norm_num) <;> push_cast <;> assumption
  apply le_max_of_le_right
  rcases le_total x (-1) with t|t
  · apply le_max_of_le_left
    apply tangent_bound a' (by norm_num) (by norm_num) <;> push_cast <;> assumption
  · apply le_max_of_le_right
    rcases le_total x 0 with j|j
    · apply le_max_of_le_left
      apply tangent_bound b (by decide) (by decide) <;> push_cast <;> assumption
    · apply le_max_of_le_right
      apply tangent_bound c (by decide) (by decide) <;> push_cast <;> assumption

variable {A D q : ℕ} {B : Chandee.LocalData A D q} {adj χ : ℕ → ℝ}

theorem poly_bound (K : Kernels) (h : Roots B .steinberg adj χ) (hp : 3 ∈ removed A)
    {k : ℕ} (hk : 0 < k) (hs : 3^k < 1600) :
    power K B adj χ 3 k ≤ poly (3^k) k (2*B.c 3 k) + (defect (3^k) k:ℝ) := by
  have hn : 1 < (3:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  have ⟨a,u⟩ := K.central hn hk 121
  have ⟨c,v⟩ := K.reciprocal (k := k) hn hs
  have hx := h.bound 3 (by decide) (by decide) k hk
  have hz := mul_le_mul_of_nonneg_left (h.symmetric 3 (by decide) (by decide) k hk)
    (K.D_nonneg hn hs k)
  unfold power poly defect
  rw [h.absence 3 (Or.inr hp) k hk,B.absent 3 (Or.inr hp) k hk]
  push_cast
  have e := dec c v (show -((2*B.c 3 k)^2-1) ≤ 1 by linarith [sq_nonneg (2*B.c 3 k)]) (by norm_num)
  linarith only [inc a u (abs_le.mp hx).2 (by norm_num),e,hz]

theorem spherical_three (K : Kernels) (h : Roots B .steinberg adj χ) (hp : 3 ∈ removed A)
    (he : 2*B.c 3 2 = (2*B.c 3 1)^2-2) :
    powers (power K B adj χ) 3 + Real.log (B.b 3) + 0.308 ≤ quota bad 3 := by
  rw [add_assoc]
  apply pair_charges (by decide) (by decide)
  · have a := poly_bound K h hp (by decide : 0 < 1) (by decide)
    have b := poly_bound K h hp (by decide : 0 < 2) (by decide)
    rw [pow_one] at a
    rw [he,show (3:ℕ)^2 = 9 by decide] at b
    have c := comparison (by decide : 1 < 3) (B.localFactor 3 hp)
    have d := three_bound (h.bound 3 (by decide) (by decide) 1 (by decide))
    have t := Rat.cast_le (K := ℝ) |>.mpr extra_grid.2.2.2.2.2.2
    push_cast at t
    linarith only [a,b,c,d,t]
  · intro k hk hs
    have hk' : 0 < k := by omega
    have e := K.bad_power (p := 3) (k := k) (t := B.b 3) (by decide) hk' hs
      (h.bound 3 (by decide) (by decide) k hk') (h.symmetric 3 (by decide) (by decide) k hk')
      (by omega)
    unfold power
    rw [h.absence 3 (Or.inr hp) k hk',B.absent 3 (Or.inr hp) k hk']
    simpa [show k ≠ 1 by omega] using e

end Pollock.Even
