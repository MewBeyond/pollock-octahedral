module

public import Pollock.Hadamard
public import Pollock.LLS

/-! The adjoint and quadratic edge values from the Euler and zero expansions. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge

def Input (F : ℂ → ℂ) (q d : ℕ) (S : Finset ℕ) : Prop :=
  ∃ T : Trace F (L q/2) d, Nonempty (Euler F (T.r b) S)

def Adjoint (F : ℂ → ℂ) (c : ℕ → ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ 7410^2 ∧
    ∃ (T : Trace F (L q/2) 3) (E : Euler F (T.r b) ∅), E.c = c

def cost (n : ℕ) := price n + J*rate n

def gain (c : ℕ → ℝ) (n : ℕ) := (1+c n)*cost n

theorem J_nonneg : 0 ≤ J := by linarith [J_lower]

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n :=
  add_nonneg (price_nonneg n) (mul_nonneg J_nonneg (rate_nonneg n))

theorem prime_cost {p : ℕ} (hp : p.Prime) : cost p = w p*(1+J*L p) := by
  have h : 0 < L p := Chandee.Lpos hp.one_lt
  unfold cost price rate
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  change L p * w p / L p + J*(L p*w p) = _
  field_simp

def Character (F : ℂ → ℂ) (D : ℕ) : Prop :=
  Input F D 1 deleted

theorem edge_bound {F : ℂ → ℂ} {q d : ℕ} {S : Finset ℕ} (h : Input F q d S)
    {A B R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : L q/2 ≤ A)
    (hB : 4.5 - ∑ n ∈ S, rate n ≤ B) (hR : 1.725 - ∑ n ∈ S, price n ≤ R) :
    -Real.log ‖F 1‖ ≤ R + 0.036*A + 0.236*B + 0.02*d := by
  obtain ⟨T,⟨E⟩⟩ := h
  have hr : T.r b ≤ B := by linarith only [hB,euler_deriv E]
  have he := edge_integral T (Nat.cast_nonneg _)
  have hx := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr J_bounds.1)
  have hy := mul_le_mul_of_nonneg_left hr (by linarith [J_bounds.1] : 0 ≤ J)
  linarith only [he,hx,hy,euler_log E,hR,mul_le_mul_of_nonneg_right J_bounds.2 ha,
    mul_le_mul_of_nonneg_right J_bounds.2 hb]

theorem adjoint {F : ℂ → ℂ} {c : ℕ → ℝ} (h : Adjoint F c) (S : Finset ℕ) :
    -Real.log ‖F 1‖ + ∑ n ∈ S, gain c n ≤ 3.17 := by
  obtain ⟨q,hq,hu,T,E,rfl⟩ := h
  have e := Lmono hq hu
  rw [Lpow] at e
  have g := highLog (x := 7410) (y := 1) (k := 892) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num at g e
  have hc : L q/2 ≤ 8.92 := by linarith only [e,g]
  have he := edge_integral T (by norm_num)
  have hx := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr J_bounds.1)
  have hl := (retain E price_nonneg price_sum E.logarithm S).trans log_zeta
  have hr := (retain E rate_nonneg rate_sum E.derivative S).trans derivative
  have hy := mul_le_mul_of_nonneg_left hr J_nonneg
  have hi (n : ℕ) : gain E.c n = (1+E.c n)*price n + J*((1+E.c n)*rate n) := by
    unfold gain cost
    ring
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [he,hx,hl,hy,J_bounds.2]

theorem small_character {F : ℂ → ℂ} {D : ℕ} (hd : 0 < D) (hu : D < 10^10)
    (h : Character F D) :
    -2*Real.log ‖F 1‖ ≤ 5.14 + 0.004*max 0 (L D-131) := by
  have e := Lmono hd hu.le
  rw [Lpow] at e
  have g := highLog (x := 10) (y := 1) (k := 2303) (n := 1000)
    (by decide) (by decide) (by decide +kernel)
  norm_num at g e
  have a := edge_bound (A := 11.515) (B := 4) (R := 1.175) h
    (by norm_num) (by norm_num) (by linarith)
    (by linarith only [dyadic_gain.2]) (by linarith only [dyadic_gain.1])
  push_cast at a
  linarith only [a,le_max_left 0 (L D-131)]

theorem character {F : ℂ → ℂ} {D : ℕ} (hd : 0 < D) (hne : F 1 ≠ 0)
    (h : D < 10^10 → Character F D)
    (lls : 10^10 ≤ D → ‖F 1‖⁻¹ ≤ LLS.rhs (L D)) :
    -2*Real.log ‖F 1‖ ≤ 5.14 + 0.004*max 0 (L D-131) := by
  rcases lt_or_ge D (10^10) with he|he
  · exact small_character hd he (h he)
  · exact LLS.logarithmic he (norm_pos_iff.mpr hne) (lls he)

end Pollock.Edge
