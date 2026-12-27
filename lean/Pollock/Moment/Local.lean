module

public import Pollock.Moment.Grid

/-! Retain a square at each prime of the band. The multiplier a
    is common across the spectral family because the character is common. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

def mult (χ : ℕ → ℝ) (p : ℕ) := (1-χ p)/2
def radius (p : ℕ) := (b p:ℝ)/(2*c p)
def z (χ X : ℕ → ℝ) (p : ℕ) := radius p + mult χ p * X p
def fee (χ X : ℕ → ℝ) (p : ℕ) := (c p:ℝ) * z χ X p ^ 2

theorem mult_bounds {χ : ℕ → ℝ} {p : ℕ} (he : |χ p| ≤ 1) :
    0 ≤ mult χ p ∧ mult χ p ≤ 1 := by
  unfold mult
  obtain ⟨a,b⟩ := abs_le.mp he
  constructor <;> linarith

theorem cut {p : ℕ} (hp : p ∈ band) : 0 < (c p:ℝ) ∧
    0 ≤ radius p ∧ radius p ≤ 2 ∧ 2*(c p:ℝ)*radius p = (b p:ℝ) := by
  obtain ⟨h,v,w⟩ := numeric.1 p hp
  have hc : 0 < (c p:ℝ) := by exact_mod_cast h
  have hb : 0 ≤ (b p:ℝ) := by exact_mod_cast v
  have hw : (b p:ℝ) < 4*c p := by exact_mod_cast w
  refine ⟨hc,div_nonneg hb (by positivity),?_,?_⟩
  · rw [radius,div_le_iff₀ (by positivity)]
    linarith only [hw]
  · exact mul_div_cancel₀ _ (by positivity)

theorem deficit {x v r : ℝ} (hv : |v| ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 2) :
    2*r*(v*x) - (x^2-1+2*v) + (r+(1-v)/2*x)^2 ≤ 3 + r^2 := by
  obtain ⟨l,u⟩ := abs_le.mp hv
  have e := mul_nonneg (show 0 ≤ 1+v by linarith)
    (show 0 ≤ (x-r)^2+4-r^2 by nlinarith)
  have f := mul_nonneg (mul_nonneg (show 0 ≤ 1+v by linarith)
    (show 0 ≤ 1-v by linarith)) (sq_nonneg x)
  linarith only [e,f]

theorem credit {χ X : ℕ → ℝ} {p : ℕ} (hp : p ∈ band) (hv : |χ p| ≤ 1) :
    Even.cost p 1 (X p) (χ p) + fee χ X p ≤ (good p 1:ℝ) := by
  have t : lowA 121 p 1 = 0 := by
    simp only [lowA,ite_eq_right (not_lt.mpr (member hp).1.le)]
  have hb : cap (0-b p) (c p) = b p ^ 2/(4*c p) := by
    obtain ⟨_,h,w⟩ := numeric.1 p hp
    simp [cap,abs_of_nonneg h, not_le.mpr w]
  obtain ⟨hc,hr,hu,hrc⟩ := cut hp
  have hg : 3*(c p:ℝ) + c p*radius p^2 ≤ (unram 0 (b p) (c p):ℝ) := by
    rw [unram,Rat.cast_max]
    apply le_max_of_le_left
    rw [hb]
    push_cast
    unfold radius
    exact le_of_eq (by field_simp; ring)
  have eq := mul_le_mul_of_nonneg_left (deficit (x := X p) hv hr hu) hc.le
  have hh : (good p 1:ℝ) = (unram 0 (b p) (c p):ℝ)+(error p 1:ℝ) := by
    unfold good error
    simp only [pow_one,t,Rat.cast_add,b,c]
    ring
  rw [hh, Even.cost, pow_one,t]
  unfold fee z mult
  change ((↑(0:ℚ):ℝ)*X p + (b p:ℝ)*(χ p * X p) - (c p:ℝ)*(X p^2-1+2*χ p) +
    (error p 1:ℝ)) + _ ≤ _
  rw [Rat.cast_zero]
  have rew := congrArg (fun y : ℝ => y*(χ p * X p)) hrc
  linarith only [hg,eq,rew]

theorem single (f : ℕ → ℕ → ℝ) {p : ℕ} (hp : p ∈ band) :
    powers f p = f p 1 := by
  obtain ⟨a,h,_⟩ := member hp
  unfold powers
  rw [sum_eq_single_of_mem 0 (by decide : 0 ∈ range 10)]
  · simp [show p < 1600 by omega]
  · intro j _ hj
    have u : 1600 ≤ p^(j+1) := by
      apply (show 1600 ≤ 121^2 by decide).trans
      exact (Nat.pow_le_pow_left a.le 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact ite_eq_right (not_lt.mpr u)

variable {A D q : ℕ} {B : Chandee.LocalData A D q} {adj χ : ℕ → ℝ}

theorem paid (K : Kernels) (h : Roots B .steinberg adj χ) {p : ℕ} (hp : p ∈ band) :
    powers (power K B adj χ) p + fee χ (fun t => 2*B.c t 1) p ≤ quota good p - discount p := by
  obtain ⟨hl,hu,hp'⟩ := member hp
  have hz : discount p = 0 := by
    unfold discount
    split_ifs <;> first | omega | norm_num
  have a := Even.cost_bound K h (by omega : 2 < p) hp' (by decide : 0 < 1)
    (by rw [pow_one]; omega)
  have s := h.eta p (by omega) hp' 1 (by decide)
  rw [pow_one] at a s
  have bnd := charges_bound (f := fun u k => (good u k:ℝ)) (u := good) p
    (fun _ _ _ => le_rfl)
  rw [single _ hp] at bnd
  rw [single _ hp,hz,sub_zero]
  exact (add_le_add_left a _).trans ((credit (X := fun t => 2*B.c t 1) hp s).trans bnd)

end Pollock.Moment
