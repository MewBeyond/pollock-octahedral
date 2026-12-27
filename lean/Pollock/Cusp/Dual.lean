module

public import Pollock.Cusp.Discriminant

/-! The dual frequency index. For B = 2H the numerator is the
    integral form defined by adj H and the denominator is 4 det H. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Matrix
open scoped Matrix

def Integral.half (q : Integral) : Three ℤ :=
  !![q.a,q.ab/2,q.ca/2; q.ab/2,q.b,q.bc/2; q.ca/2,q.bc/2,q.c]

def Integral.dualZ (q : Integral) (v : Triple ℤ) : ℤ :=
  v ⬝ᵥ q.half.adjugate *ᵥ v

def Integral.frequency (q : Integral) (v : Triple ℤ) : ℕ := (q.dualZ v).toNat

variable {q : Integral}

theorem Genus.twice (g : Genus q) : (2:ℤ) • q.half = q.gram := by
  have a : 2*(q.ab/2) = q.ab := Int.mul_ediv_cancel' (g.even 0 1)
  have b : 2*(q.bc/2) = q.bc := Int.mul_ediv_cancel' (g.even 1 2)
  have c : 2*(q.ca/2) = q.ca := Int.mul_ediv_cancel' (g.even 0 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Integral.half,Integral.gram,a,b,c]

theorem Genus.quadratic (g : Genus q) (v : Triple ℤ) :
    q.eval v = v ⬝ᵥ q.half *ᵥ v := by
  have w : v ⬝ᵥ q.gram *ᵥ v = 2*q.eval v := by
    simp [Integral.gram,Integral.eval,dotProduct,mulVec,Fin.sum_univ_three]
    ring
  rw [← g.twice,smul_mulVec,dotProduct_smul,smul_eq_mul] at w
  exact (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) w).symm

theorem Genus.det_abs (g : Genus q) : q.half.det.natAbs = 7410 := by
  have h := g.discriminant
  rw [← g.twice,det_smul,Fintype.card_fin,Int.natAbs_mul] at h
  change 8*q.half.det.natAbs = 59280 at h
  omega

theorem Genus.inverse (g : Genus q) (v : Triple ℤ) :
    q.eval (q.half.adjugate *ᵥ v) = q.half.det * q.dualZ v := by
  rw [g.quadratic,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul,dotProduct_comm,Integral.dualZ]

theorem Genus.minor (g : Genus q) : 0 < q.b*q.c-(q.bc/2)^2 := by
  have hc : 0 < q.c := by
    simpa [Integral.eval] using g.positive ![0,0,1] (by simp)
  have y := g.positive ![0,q.c,-(q.bc/2)] (by
    intro h
    have t := congrFun h 1
    exact hc.ne' t)
  have h : q.bc = 2*(q.bc/2) := (Int.mul_ediv_cancel' (g.even 1 2)).symm
  have e : q.eval ![0,q.c,-(q.bc/2)] = q.c*(q.b*q.c-(q.bc/2)^2) := by
    simp [Integral.eval]
    linear_combination -(q.c*(q.bc/2))*h
  rw [e] at y
  exact pos_of_mul_pos_right y hc.le

theorem Genus.det (g : Genus q) : q.half.det = 7410 := by
  have h := Integral.nonneg g.positive (q.half.adjugate *ᵥ Pi.single 0 1)
  rw [g.inverse,Integral.dualZ,mulVec_single_one,single_dotProduct,one_mul,
    Matrix.col_apply,adjugate_fin_three] at h
  change 0 ≤ q.half.det * (q.b*q.c-(q.bc/2)*(q.bc/2)) at h
  rw [← sq] at h
  have hn := nonneg_of_mul_nonneg_left h g.minor
  have hd := g.det_abs
  omega

theorem Genus.determinant (g : Genus q) : q.gram.det = 59280 := by
  rw [← g.twice,det_smul,g.det,Fintype.card_fin]
  norm_num

theorem Genus.frequency_pos (g : Genus q) {v : Triple ℤ} (hv : v ≠ 0) :
    0 < q.frequency v := by
  have w : q.half.adjugate *ᵥ v ≠ 0 := by
    intro h
    have t := congrArg (fun u => q.half *ᵥ u) h
    simp only [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,g.det,mulVec_zero] at t
    exact hv ((smul_eq_zero.mp t).resolve_left (by decide))
  have h := g.positive _ w
  rw [g.inverse,g.det] at h
  unfold Integral.frequency
  omega

theorem Integral.frequency_zero (q : Integral) : q.frequency 0 = 0 := by
  simp [Integral.frequency,Integral.dualZ]

theorem Genus.scaled_inverse (g : Genus q) (v : Triple ℤ) :
    q.gram *ᵥ (q.half.adjugate *ᵥ v) = (14820:ℤ) • v := by
  rw [← g.twice,smul_mulVec,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,g.det,smul_smul]
  rfl

theorem Genus.frequency_eq (g : Genus q) (v : Triple ℤ) :
    (q.frequency v:ℤ) = v ⬝ᵥ q.half.adjugate *ᵥ v := by
  have h := Integral.nonneg g.positive (q.half.adjugate *ᵥ v)
  rw [g.inverse,g.det] at h
  exact Int.toNat_of_nonneg (by omega : 0 ≤ q.dualZ v)

def clears (n : ℕ) := ∀ v : Triple ℤ, 29640 ∣ n*mainForm.frequency v

theorem least_level (n : ℕ) : clears n ↔ 29640 ∣ n := by
  constructor
  · intro h
    have a : 29640 ∣ n*494 := h ![1,0,0]
    have b : 29640 ∣ n*390 := h ![0,1,0]
    have c : 29640 ∣ n*285 := h ![0,0,1]
    omega
  · exact fun h _ => dvd_mul_of_dvd_left h _

end Pollock.Waibel
