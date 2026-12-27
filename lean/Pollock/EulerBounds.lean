module

public import Pollock.Euler
public import Pollock.Conductor

/-! Euler inputs for the real logarithmic derivative. At a prime power
    the coefficient is a root-power sum. At other indices the weight is zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge

open ArithmeticFunction Finset

def deleted : Finset ℕ := {2,4,8,16}

theorem power_two {j : ℕ} (hj : 0 < j) :
    price (2^j) = w 2 ^ j / j ∧ rate (2^j) = Real.log 2*w 2 ^ j := by
  have h : w (↑(2^j:ℕ):ℝ) = w 2^j := by
    unfold w
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num)]
  unfold price rate L
  rw [vonMangoldt_apply_pow hj.ne',vonMangoldt_apply_prime Nat.prime_two,h]
  push_cast
  rw [Real.log_pow]
  have ht : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact ⟨by field_simp,rfl⟩

theorem four_cost (f : ℕ → ℝ) :
    ∑ n ∈ deleted, f n = f (2^1)+f (2^2)+f (2^3)+f (2^4) := by
  norm_num [deleted,sum_insert]
  ring

theorem dyadic_gain : 0.55 ≤ ∑ n ∈ deleted, price n ∧ 0.5 ≤ ∑ n ∈ deleted, rate n := by
  rw [four_cost price,four_cost rate]
  have h₁ := power_two (by decide : 0 < 1)
  have h₂ := power_two (by decide : 0 < 2)
  have h₃ := power_two (by decide : 0 < 3)
  have h₄ := power_two (by decide : 0 < 4)
  rw [h₁.1,h₂.1,h₃.1,h₄.1,h₁.2,h₂.2,h₃.2,h₄.2]
  have h := at_two.1
  have e : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  constructor
  · calc
      _ ≤ (0.43:ℝ)^1/1+0.43^2/2+0.43^3/3+0.43^4/4 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (0.69:ℝ)*0.43^1+0.69*0.43^2+0.69*0.43^3+0.69*0.43^4 := by norm_num
      _ ≤ _ := by gcongr

structure Euler (F : ℂ → ℂ) (r : ℝ) (omitAt : Finset ℕ) where
  c : ℕ → ℝ
  rootLower : ∀ n, -1 ≤ c n
  localZero : ∀ n ∈ omitAt, c n = 0
  logarithm : HasSum (fun n => -c n*price n) (-Real.log ‖F b‖)
  derivative : HasSum (fun n => -c n*rate n) r

variable {F : ℂ → ℂ} {r : ℝ} {S : Finset ℕ}

theorem retain (E : Euler F r S) {f : ℕ → ℝ} {x y : ℝ} (hn : ∀ n, 0 ≤ f n)
    (hs : HasSum f y) (h : HasSum (fun n => -E.c n*f n) x) (R : Finset ℕ) :
    x + ∑ n ∈ R, (1+E.c n) * f n ≤ y := by
  let g (n : ℕ) := if n ∈ R then (1+E.c n)*f n else 0
  have hg : HasSum g (∑ n ∈ R, (1+E.c n)*f n) := by
    have e : HasSum g (∑ n ∈ R, g n) := hasSum_sum_of_ne_finset_zero (s := R) (f := g) (by
      intro n h'
      simp [g,h'])
    convert e using 1
    exact sum_congr rfl (fun i hi => (ite_eq_left hi).symm)
  refine hasSum_le ?_ (h.add hg) hs
  intro n
  by_cases h' : n ∈ R
  · simp only [g,ite_eq_left h']
    exact le_of_eq (by ring)
  · simp only [g,ite_eq_right h',add_zero]
    exact mul_le_of_le_one_left (hn n) (by linarith only [E.rootLower n])

theorem majorize (E : Euler F r S) {f : ℕ → ℝ} {x y : ℝ} (hn : ∀ n, 0 ≤ f n)
    (hs : HasSum f y) (h : HasSum (fun n => -E.c n*f n) x) :
    x + ∑ n ∈ S, f n ≤ y := by
  have e := retain E hn hs h S
  have t : ∑ n ∈ S, (1+E.c n)*f n = ∑ n ∈ S, f n :=
    sum_congr rfl (fun i hi => by simp [E.localZero i hi])
  rwa [t] at e

theorem log_zeta : Real.log Z ≤ 1.725 := by
  have e := Chandee.log_hi (x := 561) (y := 100) (k := 1725) (d := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at e
  exact (Real.log_le_log (by linarith [Z_bounds.1] : 0 < Z)
    (show Z ≤ 561/100 by linarith [Z_bounds.2])).trans (by linarith)

theorem euler_log (E : Euler F r S) : -Real.log ‖F b‖ + ∑ n ∈ S, price n ≤ 1.725 :=
  (majorize E price_nonneg price_sum E.logarithm).trans log_zeta

theorem euler_deriv (E : Euler F r S) : r + ∑ n ∈ S, rate n ≤ 4.5 :=
  (majorize E rate_nonneg rate_sum E.derivative).trans derivative

end Pollock.Edge
