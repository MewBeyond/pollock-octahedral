module

public import Pollock.Even.Grid
public import Pollock.Sharp.Sum

/-! Couple the first two prime powers at the small good primes. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Sharp Finset

theorem pair_charges {p : ℕ} (hp : p < 1600) (hs : p^2 < 1600)
    (f : ℕ → ℕ → ℝ) (u : ℕ → ℕ → ℚ) (c : ℝ)
    (h : f p 1 + f p 2 + c ≤ (u p 1:ℝ) + u p 2)
    (ht : ∀ k : ℕ, 3 ≤ k → p^k < 1600 → f p k ≤ u p k) :
    powers f p + c ≤ quota u p := by
  have e := charges_bound (f := fun r k => (u r k:ℝ)) (u := u) p (fun _ _ _ => le_rfl)
  apply le_trans _ e
  let tail (v : ℕ → ℕ → ℝ) := ∑ i ∈ range 8, if p^(i+3) < 1600 then v p (i+3) else 0
  have id (v : ℕ → ℕ → ℝ) : powers v p = tail v + v p 2 + v p 1 := by
    unfold powers tail
    rw [show 10 = 9+1 by decide,sum_range_succ' _ 9,sum_range_succ' _ 8]
    simp only [zero_add,pow_one,ite_eq_left hp,ite_eq_left hs]
  have cmp : tail f ≤ tail (fun r k => (u r k:ℝ)) := by
    apply sum_le_sum
    intro i _
    split
    · exact ht _ (by omega) (by assumption)
    exact le_rfl
  rw [id,id]
  linarith only [cmp,h]

def cost (p k : ℕ) (x e : ℝ) : ℝ :=
  (lowA 121 (p^k) k:ℝ)*x + (lowA 900 (p^k) k:ℝ)*(e*x) -
    (lowD (p^k) k:ℝ)*(x^2-1+2*e) + (error p k:ℝ)

variable {A D q : ℕ} {B : Chandee.LocalData A D q} {adj χ : ℕ → ℝ}

theorem cost_bound (K : Kernels) (h : Roots B .steinberg adj χ)
    {p k : ℕ} (hp : 2 < p) (pr : p.Prime) (hk : 0 < k) (hs : p^k < 1600) :
    power K B adj χ p k ≤ cost p k (2*B.c p k) (χ (p^k)) := by
  have hn : 1 < p^k := one_lt_pow₀ (by omega : 1 < p) hk.ne'
  obtain ⟨a,u⟩ := K.central hn hk 121
  obtain ⟨b,v⟩ := K.central hn hk 900
  obtain ⟨c,w⟩ := K.reciprocal (k := k) hn hs
  have hx := h.bound p hp pr k hk
  have he := h.eta p hp pr k hk
  have hm : χ (p^k)*(2*B.c p k) ≤ 2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul he hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hn' : -((2*B.c p k)^2-1+2*χ (p^k)) ≤ 3 := by
    linarith only [(abs_le.mp he).1,sq_nonneg (2*B.c p k)]
  have hz := mul_le_mul_of_nonneg_left (h.symmetric p hp pr k hk) (K.D_nonneg hn hs k)
  unfold power cost error
  rw [h.twist p pr k hk]
  dsimp only
  push_cast
  linarith only [inc a u (abs_le.mp hx).2 (by norm_num),inc b v hm (by norm_num),
    dec c w hn' (by norm_num),hz]

theorem positive_sign {p : ℕ} {x e : ℝ} (hx : |x| ≤ 2) (he : e = 0 ∨ e = 1) :
    cost p 1 x e ≤ (direct p:ℝ) := by
  unfold cost direct
  dsimp only
  rw [pow_one, Rat.cast_add,Rat.cast_max]
  apply add_le_add_left
  rcases he with rfl|rfl
  · apply le_max_of_le_left
    have h := cap_bound (v := lowA 121 p 1) (lowD_nonneg p 1) hx
    push_cast
    linarith only [h]
  · apply le_max_of_le_right
    have h := cap_bound (v := lowA 121 p 1+lowA 900 p 1) (lowD_nonneg p 1) hx
    push_cast at h ⊢
    linarith only [h]

theorem negative_sign {p : ℕ} (hp : small p) {x : ℝ} (hx : |x| ≤ 2) :
    cost p 1 x (-1) + cost p 2 (x^2-2) 1 ≤ (pair p:ℝ) := by
  have a := (good_grid hp).2.2
  have b := cap_bound (v := lowA 121 p 1-lowA 900 p 1)
    (c := lowD p 1-(lowA 121 (p^2) 2+lowA 900 (p^2) 2))
    (by exact_mod_cast sub_nonneg.mpr a) hx
  have c := mul_nonneg (lowD_nonneg (p^2) 2) (sq_nonneg (x^2-2))
  unfold cost pair
  simp only [pow_one]
  push_cast at b ⊢
  linarith only [b,c]

theorem good_power (K : Kernels) (h : Roots B .steinberg adj χ)
    {p k : ℕ} (hp : 2 < p) (pr : p.Prime) (hk : 0 < k) (hs : p^k < 1600) :
    power K B adj χ p k ≤ (good p k:ℝ) := by
  have e := K.good_power (by omega : 1 < p) hk hs (h.bound p hp pr k hk) (h.eta p hp pr k hk)
  have hn := one_lt_pow₀ (by omega : 1 < p) hk.ne'
  have r := mul_le_mul_of_nonneg_left (h.symmetric p hp pr k hk) (K.D_nonneg hn hs k)
  unfold power
  rw [h.twist p pr k hk]
  linarith only [r,e]

/-- Unramified spherical roots give the second trace by squaring. -/
def CompatiblePair (B : Chandee.LocalData A D q) (χ : ℕ → ℝ) (p : ℕ) :=
  (χ p = 0 ∨ χ p = 1) ∨
    (χ p = -1 ∧ χ (p^2) = 1 ∧ 2*B.c p 2 = (2*B.c p 1)^2-2)

theorem small_bound (K : Kernels) (h : Roots B .steinberg adj χ)
    {p : ℕ} (m : small p) (e : CompatiblePair B χ p) :
    powers (power K B adj χ) p + (save p:ℝ) ≤ quota good p := by
  have ⟨hp,pr,hl,hs⟩ : 2 < p ∧ p.Prime ∧ p < 1600 ∧ p^2 < 1600 := by
    rcases m with rfl|rfl|rfl|rfl <;> decide
  apply pair_charges hl hs
  · have ha := cost_bound K h hp pr (by decide : 0 < 1) (by simpa)
    rw [pow_one] at ha
    have hx := h.bound p hp pr 1 (by decide)
    have g := good_grid m
    rcases e with e|⟨u,v,w⟩
    · have c := Rat.cast_le (K := ℝ) |>.mpr g.1
      push_cast at c
      have d := positive_sign (p := p) hx e
      have hb := good_power K h hp pr (by decide : 0 < 2) hs
      linarith only [ha,hb,c,d]
    · have c := Rat.cast_le (K := ℝ) |>.mpr g.2.1
      push_cast at c
      have hb := cost_bound K h hp pr (by decide : 0 < 2) hs
      rw [u] at ha
      rw [v,w] at hb
      linarith only [ha,hb,c,negative_sign m hx]
  · intro k hk hm
    exact good_power K h hp pr (by omega) hm

end Pollock.Even
