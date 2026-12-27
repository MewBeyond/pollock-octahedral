module

public import Pollock.Cusp.Collapse
public import Pollock.Cusp.Domain
public import Mathlib.NumberTheory.Modular

/-! The Petersson density is invariant under Gamma0(29640).
    Once a contraction is known for every group element, its inverse
    recovers equality without any choice of half-integral multiplier. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Matrix Real Complex UpperHalfPlane ModularGroup CongruenceSubgroup Jacobi
open scoped MatrixGroups Modular

def density (a : Average) (z : ℍ) : ℝ := ‖a.cusp z‖^2 * (√z.im)^3

theorem theta_periodic (q : Integral) (z : ℂ) (m : ℤ) :
    theta q (z + m) = theta q z := by
  refine tsum_congr fun v => ?_
  let k := q.eval v
  have e : -↑π * (-2 * I * (z+m)) * ((k:ℤ):ℝ) =
      -↑π * (-2 * I * z) * ((k:ℤ):ℝ) + ((m*k:ℤ):ℂ)*(2*π*I) := by
    push_cast
    ring
  rw [direct,direct,heat,heat,e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem periodic (a : Average) (n : ℤ) (z : ℍ) :
    density a (T^n • z) = density a z := by
  simp only [density,im_T_zpow_smul,coe_T_zpow_smul_eq,Average.cusp,theta_periodic]

variable {N d : ℕ} {r : Bottom N d}

theorem row_action (p : Row.Lift r) (z : ℍ) :
    ((p.A • z:ℍ):ℂ) = p.move z := by
  rw [coe_specialLinearGroup_apply,p.lower]
  simp [Row.Lift.move,Row.Lift.den]

theorem row_height (p : Row.Lift r) (z : ℍ) :
    (p.A • z : ℍ).im = z.im/‖p.den z‖^2 := by
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply,p.lower,
    Complex.normSq_eq_norm_sq]
  simp [Row.Lift.den]

theorem density_row (a : Average) (p : Row.Lift r) (z : ℍ) :
    density a (p.A • z) = ‖transform a p z‖^2 * (√z.im)^3 := by
  rw [density,row_action,row_height,Real.sqrt_div z.im_pos.le,Real.sqrt_sq (norm_nonneg _),
    transform,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      unfold Row.Lift.norming; positivity),Row.Lift.norming]
  rw [div_pow,div_pow,← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt (norm_nonneg _)]
  ring

theorem upper (a : Average) {M : SL(2, ℤ)} (h : M ∈ Gamma0 29640)
    (hc : 0 < M 1 0) (z : ℍ) : density a (M • z) ≤ density a z := by
  obtain ⟨d,-,u,hu,hv⟩ := Row.bottom 29640 M
  let p : Row.Lift u := ⟨(M 1 0).toNat,by omega,M,
    (Int.toNat_of_nonneg hc.le).symm,hu.symm,hv.symm⟩
  have hd : 29640 ∣ p.c := by
    have e : (p.A 1 0:ZMod 29640) = 0 := Gamma0_mem.mp h
    rwa [p.lower,Int.cast_natCast,ZMod.natCast_eq_zero_iff] at e
  change density a (p.A • z) ≤ _
  rw [density_row]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (p.contraction a hd z.im_pos) 2) (by positivity)

theorem density_le (a : Average) {M : SL(2, ℤ)} (h : M ∈ Gamma0 29640) (z : ℍ) :
    density a (M • z) ≤ density a z := by
  rcases lt_trichotomy 0 (M 1 0) with hp|he|hn
  · exact upper a h hp z
  · obtain ⟨n,en⟩ := exists_eq_T_zpow_of_c_eq_zero he.symm
    exact (congrArg (density a) (en z)).le.trans (periodic a n z).le
  · have hem : -M ∈ Gamma0 29640 := by
      simpa [Gamma0_mem] using h
    have hp : 0 < (-M) 1 0 := by simpa using hn
    rw [← SL_neg_smul M z]
    exact upper a hem hp z

theorem density_invariant (a : Average) {M : SL(2, ℤ)} (h : M ∈ Gamma0 29640) (z : ℍ) :
    density a (M • z) = density a z := by
  apply le_antisymm (density_le a h z)
  simpa only [inv_smul_smul] using density_le a ((Gamma0 _).inv_mem h) (M • z)

end Pollock.Waibel
