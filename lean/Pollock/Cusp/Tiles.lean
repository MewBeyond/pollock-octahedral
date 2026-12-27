module

public import Pollock.Cusp.Invariant

/-! Unfolding the integral over the usual closed modular domain.
    Coverage and disjointness in the interior use the action on ℍ. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Matrix Real Complex UpperHalfPlane ModularGroup CongruenceSubgroup MeasureTheory Set
open scoped MatrixGroups Modular

namespace Tile

abbrev Cosets := Row.Space 29640

theorem cover (z : ℍ) : ∃ c : Cosets, ∃ w ∈ 𝒟, ∃ M ∈ Gamma0 29640, M • (c.out • w) = z := by
  obtain ⟨A,hA⟩ := ModularGroup.exists_smul_mem_fd z
  let c := Row.coset 29640 A⁻¹
  have e := Quotient.exact (Quotient.out_eq c)
  refine ⟨c,A • z,hA,A⁻¹*c.out⁻¹,QuotientGroup.rightRel_apply.mp e,?_⟩
  rw [mul_smul,inv_smul_smul,inv_smul_smul]

theorem disjoint {A B M : SL(2, ℤ)} (h : M ∈ Gamma0 29640) {z w : ℍ}
    (hz : z ∈ 𝒟ᵒ) (hw : w ∈ 𝒟) (he : M • (A • z) = B • w) :
    Row.coset 29640 A = Row.coset 29640 B ∧ z = w := by
  have e : (B⁻¹*M*A) • z = w := by rw [mul_smul,mul_smul,he,inv_smul_smul]
  have eh : (B⁻¹*M*A) • z ∈ 𝒟 := e.symm ▸ hw
  have e' : M*A*B⁻¹ ∈ Gamma0 29640 ∧ z = w := by
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fd hz eh with hp|hn
    · rw [hp,one_smul] at e
      rw [mul_assoc] at hp
      rw [← inv_mul_eq_one.mp hp,mul_inv_cancel]
      exact ⟨(Gamma0 _).one_mem,e⟩
    · rw [hn,SL_neg_smul,one_smul] at e
      have h1 : M*A = -B := by
        rw [mul_assoc] at hn
        simpa using congrArg (fun D : SL(2, ℤ) => B*D) hn
      rw [h1,neg_mul,mul_inv_cancel,Gamma0_mem]
      exact ⟨by simp,e⟩
  refine ⟨?_,e'.2⟩
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa only [← mul_assoc,inv_mul_cancel,one_mul] using (Gamma0 _).mul_mem ((Gamma0 _).inv_mem h) e'.1

def pull (a : Average) (c : Cosets) (z : ℍ) := density a (c.out • z)

theorem pull_eq (a : Average) (A : SL(2, ℤ)) (z : ℍ) :
    pull a (Row.coset 29640 A) z = density a (A • z) := by
  let c := Row.coset 29640 A
  have h : c.out * A⁻¹ ∈ Gamma0 29640 :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq c).symm)
  change density a (c.out • z) = _
  simpa only [mul_smul,inv_smul_smul] using density_invariant a h (A • z)

def point {x : ℝ} (hx : 0 < x) (t : ℝ) : ℍ :=
  ⟨coordinate x t,by rw [height]; linarith⟩

theorem in_domain {x : ℝ} (hx : 0 < x) (t : ℝ) :
    point hx t ∈ 𝒟 ↔ t ∈ strip ∧ 1 ≤ t^2+(x+43/50)^2 := by
  simp [point,coordinate,ModularGroup.fd,Complex.normSq_apply,abs_le,strip,sq,neg_div]
  tauto

theorem all_points (z : ℍ) (h : z ∈ 𝒟) :
    ∃ x : ℝ, ∃ hx : 0 < x, ∃ t ∈ strip, point hx t = z := by
  have ht : z.re ∈ strip := by simpa [strip,neg_div] using abs_le.mp h.2
  have w : 1 ≤ z.re^2+z.im^2 := by simpa [sq,Complex.normSq_apply] using h.1
  have hu := height_pos ht z.im_pos w
  refine ⟨z.im-43/50,by linarith,z.re,ht,?_⟩
  ext
  simp [point,coordinate,mul_comm Complex.I]
  exact Complex.re_add_im _

open Classical in
def integrand (a : Average) (c : Cosets) (x t : ℝ) :=
  if hx : 0 < x then
    if point hx t ∈ 𝒟 then pull a c (point hx t)/(x+43/50)^2 else 0
  else 0

theorem coefficient {y : ℝ} (hy : 0 < y) :
    (√y)^3 / y^2 = y ^ ((1:ℝ)/2-1) := by
  rw [Real.rpow_sub hy,Real.rpow_one,← Real.sqrt_eq_rpow,pow_succ,Real.sq_sqrt hy.le]
  field_simp

theorem on_strip (a : Average) {N d : ℕ} {r : Bottom N d} (p : Row.Lift r)
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ strip) :
    integrand a (Row.coset 29640 p.A) x t = weighted a p x t := by
  unfold integrand weighted
  rw [dite_eq_left hx]
  by_cases e : 1 ≤ t^2+(x+43/50)^2
  · rw [ite_eq_left ((in_domain hx t).mpr ⟨ht,e⟩),ite_eq_left e,pull_eq,density_row]
    have eh : (point hx t).im = x+43/50 := height x t
    rw [eh,mul_div_assoc,coefficient (by positivity)]
    rfl
  · rw [ite_eq_right (fun m => e ((in_domain hx t).mp m).2),ite_eq_right e]

def integral (a : Average) (c : Cosets) :=
  ∫ x in Ioi (0:ℝ), ∫ t in strip, integrand a c x t

theorem integral_eq (a : Average) {N d : ℕ} {r : Bottom N d} (p : Row.Lift r) :
    integral a (Row.coset 29640 p.A) = ∫ x in Ioi (0:ℝ), horizontal a p x := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact setIntegral_congr_fun measurableSet_Icc fun _ ht => on_strip a p hx ht

theorem boundary {x : ℝ} (hx : 0 < x) :
    ∀ᵐ t : ℝ, point hx t ∈ 𝒟 ↔ point hx t ∈ 𝒟ᵒ := by
  have omit_point (u : ℝ) : ∀ᵐ t : ℝ, t ≠ u := by rw [ae_iff]; simp
  filter_upwards [omit_point (-1/2),omit_point (1/2),
    omit_point (√(1-(x+43/50)^2)),omit_point (-(√(1-(x+43/50)^2)))]
    with t hl hr hp hn
  refine ⟨fun h => ?_,fun h => fdo_subset_fd h⟩
  obtain ⟨ht,hu⟩ := (in_domain hx t).mp h
  have h1 : 1 < t^2+(x+43/50)^2 := by
    apply lt_of_le_of_ne hu
    intro e
    have hs : √(1-(x+43/50)^2) = |t| := by
      rw [show 1-(x+43/50)^2 = t^2 by linarith,Real.sqrt_sq_eq_abs]
    rcases le_total 0 t with he|he
    · exact hp ((abs_of_nonneg he).symm.trans hs.symm)
    · rw [hs,abs_of_nonpos he,neg_neg] at hn
      exact hn rfl
  have h2 : |t| < 1/2 := abs_lt.mpr ⟨by linarith [lt_of_le_of_ne ht.1 (Ne.symm hl)],
    lt_of_le_of_ne ht.2 hr⟩
  simpa [point,coordinate,ModularGroup.fdo,Complex.normSq_apply,sq] using And.intro h1 h2

open Classical in
theorem interior_integral (a : Average) (c : Cosets) {x : ℝ} (hx : 0 < x) :
    (∫ t in strip, integrand a c x t) =
      ∫ t in strip, if point hx t ∈ 𝒟ᵒ then pull a c (point hx t)/(x+43/50)^2 else 0 := by
  apply setIntegral_congr_ae measurableSet_Icc
  filter_upwards [boundary hx] with t ht
  intro _
  simp only [integrand,dite_eq_left hx,ht]

end Tile
end Pollock.Waibel
