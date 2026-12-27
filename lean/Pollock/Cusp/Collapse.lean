module

public import Pollock.Cusp.Support
public import Pollock.Cusp.Expansion

/-! On the level subgroup the Fourier expansion collapses to the
    original theta series times a common scalar. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Row.Lift

open Real Complex Matrix Jacobi ZMod
open scoped Matrix

variable {N d : ℕ} {r : Bottom N d} (p : Lift r) {q : Integral} {z : ℂ}

theorem inverse_mod : (p.A 0 0:ZMod p.c)*p.A 1 1 = 1 := by
  have w := det_mod p.A p.c
  rw [p.lower,Int.cast_natCast,ZMod.natCast_self,mul_zero,sub_zero] at w
  exact w

theorem dual_image (g : Genus q) (hz : 0 < z.im) (v : Triple ℤ) :
    dual q (p.lambda z)⁻¹ (q.gram *ᵥ v) =
      stdAddChar (((p.A 1 1*q.eval v:ℤ)):ZMod p.c) * direct q (-2*I*z) v := by
  have e : (q.frequency (q.gram *ᵥ v):ℝ) = 29640*((q.eval v:ℤ):ℝ) := by
    exact_mod_cast g.frequency_image v
  rw [dual,e,p.lambda_eq hz,inv_div,den,stdAddChar_coe,direct,heat,heat,← Complex.exp_add]
  push_cast
  congr 1
  have hc : (p.c:ℂ) ≠ 0 := by exact_mod_cast p.pos.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem collapse (g : Genus q) (hc : 29640 ∣ p.c) (hz : 0 < z.im) :
    p.slash q z = p.leading z * theta q z := by
  let f (v : Triple ℤ) := q.gauss (p.A 0 0) (linear p.c v) * p.coefficient q z v
  have s : Function.support f ⊆ Set.range q.gram.mulVec := by
    intro v hv
    apply support g hc (p.A 0 0 : ZMod p.c)
    intro e
    exact hv (show f v = 0 by unfold f;rw [e,zero_mul])
  have h : HasSum f (p.slash q z) := p.transformation g hz
  rw [← h.tsum_eq,← g.injective.tsum_eq s,theta,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e := complete_square q _ _ p.inverse_mod v
  rw [genus_constant (g.equivalent p.c)] at e
  unfold f coefficient leading
  rw [p.dual_image g hz,e]
  ring

theorem absolute (hc : 29640 ∣ p.c) (hz : 0 < z.im) : ‖p.leading z‖ ≤ 1 := by
  rw [leading,norm_mul,p.constant_norm hz,← div_eq_mul_one_div]
  have h := genus_multiplier (main_genus.equivalent p.c) p.unit 0
  rw [Nat.gcd_eq_right hc,show radical 29640 = 59280 by decide +kernel] at h
  simpa using h

theorem cusp_collapse (a : Average) (hc : 29640 ∣ p.c) (hz : 0 < z.im) :
    transform a p z = p.leading z * a.cusp z := by
  have e : transform a p z =
      p.slash mainForm z - ∑ i, (a.w i:ℂ)*p.slash (a.Q i) z := by
    simp only [transform,Average.cusp,slash,sub_div,Finset.sum_div,mul_div_assoc]
  rw [e,p.collapse main_genus hc hz,Average.cusp,mul_sub,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p.collapse (a.genus i) hc hz,mul_left_comm]

theorem contraction (a : Average) (hc : 29640 ∣ p.c) (hz : 0 < z.im) :
    ‖transform a p z‖ ≤ ‖a.cusp z‖ := by
  rw [p.cusp_collapse a hc hz,norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (p.absolute hc hz) (norm_nonneg (a.cusp z))

end Pollock.Waibel.Row.Lift
