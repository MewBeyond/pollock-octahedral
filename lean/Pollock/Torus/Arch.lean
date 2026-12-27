module

public import Pollock.Torus.Infinite
public import Mathlib.NumberTheory.ZetaValues

/-! Archimedean normalizations in the completed period identity.
    At infinity the quaternionic representation is trivial, and the
    period integral uses the volume two of the compact quotient. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus

open Complex

def zetaTwo := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^2

def zetaArch := ‖Gammaℝ 2‖
def etaArch := ‖Gammaℝ (1+1)‖
def baseArch := ‖Gammaℂ (1/2+1/2)‖^2
def adjArch := ‖Gammaℝ (1+1)*Gammaℂ (1+1)‖
def betaArch := etaArch*adjArch/(baseArch*zetaArch)*Infinite.quotient

def rhs (B C T : ℝ) :=
  (zetaArch*zetaTwo)*(baseArch*B)/(2*(adjArch*C))*betaArch*T

theorem gammaR_two : Gammaℝ 2 = 1/(Real.pi:ℂ) := by
  have h := Gammaℝ_mul_Gammaℝ_add_one 1
  rw [Gammaℝ_one,one_mul,one_add_one_eq_two,Gammaℂ_one] at h
  exact h

theorem eta_arch : etaArch = 1/Real.pi := by
  rw [etaArch,one_add_one_eq_two,gammaR_two,norm_div,norm_one,
    Complex.norm_of_nonneg Real.pi_pos.le]

theorem base_arch : baseArch = (1/Real.pi)^2 := by
  rw [baseArch,show (1:ℂ)/2+1/2=1 by norm_num,Gammaℂ_one,norm_div,norm_one,
    Complex.norm_of_nonneg Real.pi_pos.le]

theorem adj_arch : adjArch = 1/(2*Real.pi^3) := by
  rw [adjArch,norm_mul, Gammaℂ_add_one one_ne_zero, one_add_one_eq_two, gammaR_two,
    Gammaℂ_one, mul_one, norm_div,norm_one, Complex.norm_of_nonneg Real.pi_pos.le,
    norm_div,norm_div,norm_div,norm_one, Complex.norm_of_nonneg Real.pi_pos.le, norm_ofNat]
  ring

theorem zeta_arch : zetaArch = 1/Real.pi := by
  rw [zetaArch,gammaR_two,norm_div,norm_one,Complex.norm_of_nonneg Real.pi_pos.le]

theorem beta_arch : betaArch = 1/Real.pi := by
  rw [betaArch,Infinite.volume_two,eta_arch,adj_arch,base_arch,zeta_arch]
  have h := Real.pi_pos
  field_simp

theorem reduce_arch (B C T : ℝ) (hc : 0 < C) :
    rhs B C T = (Real.pi^2/6)/Real.pi * B/C*T := by
  rw [rhs,base_arch,adj_arch,zeta_arch,beta_arch,zetaTwo,hasSum_zeta_two.tsum_eq]
  have h := Real.pi_pos
  field_simp

end Pollock.Torus
