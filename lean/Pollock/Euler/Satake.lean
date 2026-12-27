module

public import Pollock.Torus.Place

/-! The same local parameters simultaneously determine the standard
    and adjoint traces and the Euler quotient in the toric integral. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee.Satake

def spherical (p : ℕ) (c adj : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧
    (∀ k, 0 < k → c k = (z^k).re ∧ adj (p^k) = 1 + 2*(z^(2*k)).re) ∧
    b = quotient p (sphericalAdj p z.re) (sphericalBase p z.re)

def special (p : ℕ) (c adj : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (∀ k, 0 < k → 2*c k = ε^k / Real.sqrt (p^k:ℕ) ∧ adj (p^k) = 1/(p^k:ℕ)) ∧
    b = quotient p (1-(1/(p:ℝ))^2)⁻¹ (1-ε/p)⁻¹

def model (p q : ℕ) (c adj : ℕ → ℝ) (b : ℝ) : Prop :=
  if p ∣ q then special p c adj b else spherical p c adj b

variable {p q k : ℕ} {c adj : ℕ → ℝ} {b : ℝ}

theorem double {z : ℂ} (u : ‖z‖ = 1) (k : ℕ) :
    (z^(2*k)).re = 2*(z^k).re^2-1 := by
  have t := Complex.sq_norm (z^k)
  rw [Complex.normSq_apply,norm_pow,u,one_pow,one_pow] at t
  rw [mul_comm, pow_mul, sq, Complex.mul_re]
  nlinarith only [t]

theorem spherical.traces (h : spherical p c adj b) (hk : 0 < k) :
    |c k| ≤ 1 ∧ adj (p^k) = (2*c k)^2-1 := by
  obtain ⟨z,u,f,_⟩ := h
  rw [(f k hk).1,(f k hk).2,double u]
  exact ⟨(Complex.abs_re_le_norm _).trans (by rw [norm_pow,u,one_pow]), by ring⟩

theorem spherical.pair (h : spherical p c adj b) : 2*c 2 = (2*c 1)^2-2 := by
  obtain ⟨z,u,f,_⟩ := h
  have t := double u 1
  rw [mul_one,pow_one] at t
  rw [(f 1 (by decide)).1,(f 2 (by decide)).1,pow_one,t]
  ring

theorem spherical.quot (h : spherical p c adj b) : localEuler p (c 1) b := by
  have s := abs_le.mp (h.traces (by decide : 0 < 1)).1
  obtain ⟨z,u,f,r⟩ := h
  exact Or.inl ⟨s.1,s.2,by rw [(f 1 (by decide)).1,pow_one,r]⟩

theorem special.first (h : special p c adj b) :
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 2*c 1 = ε/Real.sqrt p ∧
      b = quotient p (1-(1/(p:ℝ))^2)⁻¹ (1-ε/p)⁻¹) ∧ adj p = 1/(p:ℝ) := by
  obtain ⟨ε,s,f,r⟩ := h
  have ⟨a,d⟩ := f 1 (by decide)
  rw [pow_one,pow_one] at a
  rw [pow_one] at d
  exact ⟨⟨ε,s,a,r⟩,d⟩

theorem special.quot (h : special p c adj b) : localEuler p (c 1) b := by
  obtain ⟨ε,s,e,r⟩ := h.first.1
  exact Or.inr ⟨ε,s,by rw [div_mul_eq_div_div_swap]; linarith,r⟩

theorem special.traces (h : special p c adj b) (hk : 0 < k) :
    |2*c k| = 1/Real.sqrt (p^k:ℕ) ∧ adj (p^k) = (2*c k)^2 := by
  obtain ⟨ε,s,f,_⟩ := h
  have a : |2*c k| = 1/Real.sqrt (p^k:ℕ) := by
    rw [(f k hk).1,abs_div,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases s with rfl|rfl <;> simp
  exact ⟨a,by rw [(f k hk).2,← sq_abs,a,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]⟩

theorem special.st (h : special p c adj b) (hp : 1 < p) :
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 2*c 1 = ε/Real.sqrt p ∧ b = 2*(1-ε/(p:ℝ))) ∧
    adj p = 1/(p:ℝ) ∧ ∀ j, 0 < j → 2*c j ≤ 1/Real.sqrt (p^j:ℕ) ∧ 0 ≤ adj (p^j) := by
  obtain ⟨⟨ε,s,e,r⟩,d⟩ := h.first
  refine ⟨⟨ε,s,e,r.trans (steinberg_ratio hp ε)⟩,d,fun j hj => ?_⟩
  rw [← (h.traces hj).1,(h.traces hj).2]
  exact ⟨le_abs_self _,sq_nonneg _⟩

theorem model.good (h : model p q c adj b) (hn : ¬ p ∣ q) : spherical p c adj b :=
  (ite_eq_right hn : model p q c adj b = _).mp h

theorem model.bad (h : model p q c adj b) (hd : p ∣ q) : special p c adj b :=
  (ite_eq_left hd : model p q c adj b = _).mp h

theorem model.quot (h : model p q c adj b) : localEuler p (c 1) b := by
  by_cases hd : p ∣ q
  · exact (h.bad hd).quot
  exact (h.good hd).quot

theorem model.bound (h : model p q c adj b) (hp : 0 < p) (hk : 0 < k) :
    |2*c k| ≤ 2 := by
  by_cases hd : p ∣ q
  · rw [((h.bad hd).traces hk).1]
    have t : (1:ℝ) ≤ (p^k:ℕ) := by exact_mod_cast (pow_pos hp k : 0 < p^k)
    have u : 1 ≤ Real.sqrt (p^k:ℕ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using t)
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_of_le_one_right (by norm_num) (((h.good hd).traces hk).1)

theorem model.symmetric (h : model p q c adj b) (hk : 0 < k) :
    (2*c k)^2-1 ≤ adj (p^k) := by
  by_cases hd : p ∣ q
  · rw [((h.bad hd).traces hk).2]
    linarith
  rw [((h.good hd).traces hk).2]

end Pollock.Chandee.Satake
