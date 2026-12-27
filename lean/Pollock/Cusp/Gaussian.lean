module

public import Pollock.Cusp.Three

/-! The second Gaussian transformation and the actual shell counts
    of each genus member at the comparison height 43/50. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Real

def gaussian (x : ℝ) (k : ℕ) := exp (-(speed*(x+43/50)*k)/2)

namespace Jacobi

variable {q : Integral}

def shellsAt (g : Genus q) : ((k : ℕ) × q.Shell k) ≃ {x : Triple ℤ // x ≠ 0} :=
  Equiv.ofBijective (fun p => ⟨p.2.val,p.2.property.1⟩) (by
    constructor
    · rintro ⟨k,⟨x,hx,ex⟩⟩ ⟨l,⟨y,hy,ey⟩⟩ h
      have e : x = y := congrArg Subtype.val h
      subst y
      have el : k = l := by omega
      subst l
      rfl
    · rintro ⟨x,hx⟩
      exact ⟨⟨(q.eval x).toNat,⟨x,hx,(Int.toNat_of_nonneg (g.positive x hx).le).symm⟩⟩,rfl⟩)

def alpha : ℂ := ((2/(43/50):ℝ):ℂ)
theorem alpha_pos : 0 < alpha.re := by norm_num [alpha]

theorem direct_sum (g : Genus q) :
    (∑' v, direct q alpha v) = (primal (q.shells g.positive):ℂ) := by
  have h := (plain g alpha_pos).1
  have hs := h.subtype (fun v => v ≠ 0)
  have ht := (shellsAt g).summable_iff.mpr hs
  rw [← h.tsum_subtype_add_tsum_subtype_compl {0}]
  have hz : (∑' v : ({0} : Set (Triple ℤ)), direct q alpha v.val) = 1 := by
    simp [tsum_fintype,direct,heat,Integral.eval]
  rw [hz,primal,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_tsum]
  congr 1
  apply Eq.trans ((shellsAt g).tsum_eq (fun v => direct q alpha v.val)).symm
  apply Eq.trans ht.tsum_sigma
  refine tsum_congr fun k => ?_
  have e (v : q.Shell k) : direct q alpha v.val = (exp (-(2*π*k/(43/50))):ℂ) := by
    rw [direct,v.property.2,heat,alpha,Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  change (∑' v : q.Shell k, direct q alpha v.val) = _
  simp_rw [e,tsum_const,Integral.shells,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem dual_real (v : Triple ℤ) :
    dual q alpha⁻¹ v = (gaussian 0 (q.frequency v):ℂ) := by
  rw [dual,heat,alpha,gaussian,speed,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem gain_real :
    gain alpha * ((√59280*√((50/43:ℝ)^3):ℝ):ℂ) = 1 := by
  have e : √59280*√((50/43:ℝ)^3) = (√(2/(43/50)))^3*√7410 := by
    have r : (√(2/(43/50):ℝ))^3 = √((2/(43/50):ℝ)^3) := by
      rw [pow_succ,pow_succ (2/(43/50):ℝ),Real.sqrt_mul (by positivity : (0:ℝ) ≤ (2/(43/50))^2),
        Real.sq_sqrt (by norm_num),Real.sqrt_sq (by norm_num)]
    rw [r,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 59280),
      ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ (2/(43/50))^3)]
    norm_num
  rw [e,gain,alpha,Real.sqrt_eq_rpow (2/(43/50)),Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ (2/(43/50)))]
  push_cast
  rw [one_div,inv_mul_cancel₀]
  exact mul_ne_zero (pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))))
    (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 7410)).ne')

theorem comparison (g : Genus q) : HasSum (fun v => gaussian 0 (q.frequency v))
    (√59280*√((50/43:ℝ)^3)*primal (q.shells g.positive)) := by
  obtain ⟨-,hs,h⟩ := plain g alpha_pos
  have s : Summable (fun v => gaussian 0 (q.frequency v)) := by
    apply hs.norm.congr
    intro v
    rw [dual_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold gaussian; positivity)]
  apply s.hasSum_iff.mpr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum,Complex.ofReal_mul,← direct_sum g,h,← mul_assoc,
    mul_comm _ (gain alpha),gain_real,one_mul]
  exact tsum_congr fun v => (dual_real v).symm

end Jacobi
end Pollock.Waibel
