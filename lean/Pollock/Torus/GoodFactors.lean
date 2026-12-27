module

public import Pollock.Torus.LogSeries

/-! Simplify the unramified Euler quotient in terms of the distance-one
    matrix coefficient. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus
open Chandee Real

def splitVolume (p : ℕ) (u : ℝ) :=
  ((p:ℝ)-1)/(p+1)*((1+rho p*u)/(1-rho p*u))

variable {p A D q : ℕ} {u : ℝ}

theorem pos_minus (hp : 1 < p) (hu : u ≤ 1) : 0 < 1-rho p*u := by
  simpa only [mul_neg,← sub_eq_add_neg] using pos_sign (p := p) (u := -u) hp (by linarith)

theorem split_pos (hp : 1 < p) (h : |u| ≤ 1) : 0 < splitVolume p u := by
  have a := pos_sign hp (abs_le.mp h).1
  have b := pos_minus hp (abs_le.mp h).2
  have c : (1:ℝ) < p := by exact_mod_cast hp
  unfold splitVolume
  have := sub_pos.mpr c
  positivity

theorem denominator (hp : 1 < p) (u ε : ℝ) :
    1-2*(ε*u)/√p+1/(p:ℝ) = (1+1/(p:ℝ))*(1-ε*(rho p*u)) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have e := Real.sq_sqrt h.le
  unfold rho
  generalize √p = r at e ⊢
  have hr : r ≠ 0 := by intro t;rw [t] at e;nlinarith
  field_simp
  ring_nf
  simp only [e]
  ring

namespace Factors
variable (B : LocalData A D q)

theorem outside (hp : p.Prime) (h : ¬p ∣ D) (ho : 2 < p) (hm : p ∉ removed A)
    (I : ℝ) :
    raw B p I = (1-B.value p*(1/p:ℝ))⁻¹ * (1+rho p*B.c p 1)⁻¹ *
      ((1+1/(p:ℝ))*(1-B.value p*(rho p*B.c p 1))) * I := by
  have s := abs_le.mp ((B.spherical ho hp hm).traces (by decide : 0 < 1)).1
  have e : (1-(1/(p:ℝ))^2)*sphericalAdj p (B.c p 1) / sphericalBase p (B.c p 1)
      = (1+rho p*B.c p 1)⁻¹ := by
    have t := spherical_ratio hp.one_lt s.1 s.2
    unfold quotient at t
    simp only [div_eq_mul_inv] at t ⊢
    linarith only [t]
  rw [unramified B hp h ho hm,← e]
  conv_lhs => arg 1; arg 2; arg 2; rw [sphericalBase,denominator hp.one_lt]
  rw [div_mul_eq_div_div,div_inv_eq_mul]
  ring

theorem inert (hp : p.Prime) (h : ¬p ∣ D) (ho : 2 < p) (hm : p ∉ removed A)
    (he : B.value p = -1) : raw B p 1 = 1 := by
  have k := pos_sign hp.one_lt (abs_le.mp
    ((B.spherical ho hp hm).traces (by decide : 0 < 1)).1).1
  rw [outside B hp h ho hm,he,neg_one_mul,neg_one_mul,sub_neg_eq_add,sub_neg_eq_add]
  field_simp

theorem split (hp : p.Prime) (h : ¬p ∣ D) (ho : 2 < p) (hm : p ∉ removed A)
    (he : B.value p = 1) : raw B p (splitVolume p (B.c p 1)) = 1 := by
  have s := abs_le.mp ((B.spherical ho hp hm).traces (by decide : 0 < 1)).1
  have a := pos_sign hp.one_lt s.1
  have b := pos_minus hp.one_lt s.2
  have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have e : 0 < 1-1/(p:ℝ) := by rw [sub_pos,div_lt_iff₀ (by positivity)];linarith
  rw [outside B hp h ho hm,he,one_mul,one_mul,splitVolume]
  field_simp

end Factors
end Pollock.Torus
