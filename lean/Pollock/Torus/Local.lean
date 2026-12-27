module

public import Pollock.OddFactor

/-! Odd local period ratios from the Euler denominators. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

/-- The quotient after removing the ramified discriminant. The two inputs
    are the adjoint value at one and the standard central factor. -/
def quotient (p : ℕ) (adj base : ℝ) :=
  2*(1-(1/(p:ℝ))^2)*adj/base

def sphericalAdj (p : ℕ) (u : ℝ) :=
  ((1-1/(p:ℝ))*(1-(4*u^2-2)/p+(1/(p:ℝ))^2))⁻¹

def sphericalBase (p : ℕ) (u : ℝ) :=
  (1-2*u/Real.sqrt p+1/(p:ℝ))⁻¹

def localEuler (p : ℕ) (u b : ℝ) : Prop :=
  (-1 ≤ u ∧ u ≤ 1 ∧ b = quotient p (sphericalAdj p u) (sphericalBase p u)) ∨
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ u = ε/(2*Real.sqrt p) ∧
    b = quotient p (1-(1/(p:ℝ))^2)⁻¹ (1-ε/p)⁻¹

variable {p : ℕ} {u b : ℝ}

theorem pos_sign (hp : 1 < p) (hu : -1 ≤ u) : 0 < 1+rho p*u := by
  have a := rho_bounds hp
  linarith only [a.2,mul_le_mul_of_nonneg_left hu a.1]

theorem spherical_ratio (hp : 1 < p) (hl : -1 ≤ u) (hu : u ≤ 1) :
    quotient p (sphericalAdj p u) (sphericalBase p u) = 2/(1+rho p*u) := by
  let r := Real.sqrt p
  have h : (1:ℝ) < p := by exact_mod_cast hp
  have hr : 1 < r := (Real.lt_sqrt (by norm_num)).mpr (by simpa)
  have hr' : 0 < r := by linarith
  have sq : r^2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have a : 0 < 1 - 1/(p:ℝ) := by rw [sub_pos,div_lt_iff₀ (by positivity)];linarith
  have pos : 0 < 1+rho p*u := pos_sign hp hl
  have f : 0 < 1-(4*u^2-2)/p+(1/(p:ℝ))^2 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (show u^2 ≤ 1 by nlinarith) (show (0:ℝ) ≤ p by positivity)]
  unfold quotient sphericalAdj sphericalBase
  rw [div_inv_eq_mul, mul_right_comm, ← div_eq_mul_inv,
    div_eq_div_iff (mul_pos a f).ne' pos.ne']
  unfold rho
  change 2*(1-(1/(p:ℝ))^2)*(1-2*u/r+1/p)*(1+2*r/((p:ℝ)+1)*u) = _
  rw [← sq]
  field_simp
  ring

theorem steinberg_ratio (hp : 1 < p) (ε : ℝ) :
    quotient p (1-(1/(p:ℝ))^2)⁻¹ (1-ε/p)⁻¹ = 2*(1-ε/p) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp
  have e : 0 < 1-(1/(p:ℝ))^2 := by
    field_simp
    nlinarith
  unfold quotient
  rw [div_inv_eq_mul, mul_assoc 2, mul_inv_cancel₀ e.ne',mul_one]

theorem localEuler.factor (hp : 1 < p) (e : localEuler p u b) : OddFactor p u b := by
  rcases e with ⟨l,h,rfl⟩ | ⟨ε,h,r,rfl⟩
  · exact Or.inl ⟨l,h,spherical_ratio hp l h⟩
  · exact Or.inr ⟨ε,h,r,steinberg_ratio hp ε⟩

theorem OddFactor.positive (hp : 1 < p) (e : OddFactor p u b) : 0 < b := by
  rcases e with ⟨l,_,rfl⟩ | ⟨ε,h,r,rfl⟩
  · exact div_pos (by norm_num) (pos_sign hp l)
  · have a : (1:ℝ) < p := by exact_mod_cast hp
    apply mul_pos (by norm_num)
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    rcases h with rfl|rfl <;> linarith

end Pollock.Chandee
