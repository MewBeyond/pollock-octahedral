module

public import Pollock.Poisson.Spectrum
public import Pollock.Edge

/-! The gamma term on the short interval [1,6/5]. Its oscillation
    follows directly by subtraction of two digamma series. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge
open Pollock.Poisson Real Set Finset

theorem increment {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    digam y - digam x ≤ 2*(y-x) := by
  have a := (psi_expansion (z := y) (by linarith)).sub (psi_expansion (by linarith : 1/2 ≤ x))
  have u (j : ℕ) : psi y j - psi x j ≤ (y-x)*(1/((j:ℝ)+1)^2) := by
    have h₁ : 0 < (j:ℝ)+x := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h₂ : 0 < (j:ℝ)+y := by linarith
    have e : ((j:ℝ)+1)^2 ≤ ((j:ℝ)+x)*(j+y) := by
      rw [sq]
      gcongr
      exact hx.trans hy
    unfold psi
    rw [sub_sub_sub_cancel_left]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hy)]
  have e := hasSum_le u a (Arch.basel.mul_left (y-x))
  have p : π^2/6 ≤ 2 := by nlinarith [pi_lt_d4,pi_pos]
  linarith only [e,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hy)]

theorem digam_nonpos {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) : digam x - log π ≤ 0 := by
  have a := digam_mono hx hu
  have h : digam 2 = -eulerMascheroniConstant+1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,digam_step (by norm_num),inv_one]
    simp [digam,Complex.digamma_one]
  have p : 1 ≤ log π := (le_log_iff_exp_le pi_pos).mpr
    (by linarith [pi_gt_d4,exp_one_lt_d9])
  linarith only [a,h,p,Sharp.gamma_lower]

variable (A : Arch .edge)

def gamma (x : ℝ) := A.atRay (x-1/2)

theorem arguments (i : Fin A.d) :
    1 ≤ A.z i+(1-1/2)/2 ∧ A.z i+(b-1/2)/2 ≤ 2 := by
  unfold b
  constructor <;> linarith [(A.interval i).2,A.edge_shift i]

theorem gamma_nonpos : gamma A b ≤ 0 := by
  unfold gamma Arch.atRay
  apply sum_nonpos
  intro i _
  have e := A.edge_shift i
  exact div_nonpos_of_nonpos_of_nonneg (digam_nonpos (by unfold b;linarith)
    (arguments A i).2) (by norm_num)

theorem gamma_cost (x : ℝ) (hx : x ∈ Icc 1 b) :
    gamma A b - gamma A x ≤ (A.d:ℝ)/2*(b-x) := by
  unfold gamma Arch.atRay
  rw [← sum_sub_distrib]
  have e (i : Fin A.d) :
      (digam (A.z i+(b-1/2)/2) - log π)/2 - (digam (A.z i+(x-1/2)/2) - log π)/2 ≤
        (b-x)/2 := by
    have h := increment (x := A.z i + (x-1/2)/2) (y := A.z i+(b-1/2)/2)
      (by linarith [(arguments A i).1,hx.1]) (by linarith [hx.2])
    linarith
  refine (sum_le_sum fun i _ => e i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Pollock.Edge
