module

public import Pollock.Hurwitz.Motion
public import Mathlib.GroupTheory.Congruence.Hom

/-! Projective rational Hamilton quaternions and minimal integral lifts. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Quaternion
open scoped Quaternion

def homothety : Con ℍ[ℚ]ˣ where
  r x y := ∃ a : ℚ, a ≠ 0 ∧ (x:ℍ[ℚ]) = a • (y:ℍ[ℚ])
  iseqv := by
    constructor
    · exact fun x => ⟨1,one_ne_zero,by rw [one_smul]⟩
    · rintro x y ⟨a,h,e⟩
      exact ⟨a⁻¹,inv_ne_zero h,by rw [e,inv_smul_smul₀ h]⟩
    · rintro x y z ⟨a,h,e⟩ ⟨b,k,f⟩
      exact ⟨a*b,mul_ne_zero h k,by rw [e,f,mul_smul]⟩
  mul' := by
    rintro x y z t ⟨a,h,e⟩ ⟨b,k,f⟩
    exact ⟨a*b,mul_ne_zero h k,by rw [Units.val_mul,e,f,smul_mul_smul_comm,Units.val_mul]⟩

abbrev G := homothety.Quotient

open scoped Classical in
def proj (x : H) : G :=
  if h : rat x = 0 then 1 else homothety.mk' (Units.mk0 (rat x) h)

theorem proj_eq {x y : H} (hx : rat x ≠ 0) (hy : rat y ≠ 0) :
    proj x = proj y ↔ ∃ a : ℚ, a ≠ 0 ∧ rat x = a • rat y := by
  unfold proj
  rw [dite_eq_right hx,dite_eq_right hy]
  exact homothety.eq (a := Units.mk0 _ hx) (b := Units.mk0 _ hy)

theorem proj_opposite (x : H) (hx : rat x ≠ 0) : proj (opposite x) = proj x := by
  have e : rat (opposite x) = -rat x := by
    rw [opposite,rat_sub,rat_scalar,Int.cast_zero,zero_sub]
  apply (proj_eq (by rw [e];exact neg_ne_zero.mpr hx) hx).mpr
  exact ⟨-1,by norm_num,by rw [neg_one_smul,e]⟩

theorem clear (x : ℍ[ℚ]) : ∃ (a : ℚ) (y : H), a ≠ 0 ∧ rat y = a • x := by
  let d := x.re.den*x.imI.den*x.imJ.den*x.imK.den
  have h : ∀ t : ℚ, t.den ∣ d → ∃ n : ℤ, (n:ℚ) = (d:ℚ)*t := by
    rintro t ⟨k,e⟩
    refine ⟨k*t.num,?_⟩
    rw [e]
    push_cast
    rw [mul_comm (t.den:ℚ),mul_assoc,Rat.den_mul_eq_num]
  obtain ⟨a,ha⟩ := h x.re (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
  obtain ⟨b,hb⟩ := h x.imI (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  obtain ⟨c,hc⟩ := h x.imJ (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  obtain ⟨f,hf⟩ := h x.imK (dvd_mul_left ..)
  refine ⟨d,grid a b c f,Nat.cast_ne_zero.mpr (by unfold d; positivity),?_⟩
  rw [rat_grid]
  apply Quaternion.ext <;> simp [ha,hb,hc,hf]

theorem integral (g : G) : ∃ x : H, rat x ≠ 0 ∧ proj x = g := by
  obtain ⟨u,rfl⟩ := Con.mk'_surjective (c := homothety) g
  obtain ⟨a,x,ha,hx⟩ := clear u
  have h : rat x ≠ 0 := by rw [hx];exact smul_ne_zero ha u.ne_zero
  refine ⟨x,h,?_⟩
  rw [proj,dite_eq_right h]
  exact (homothety.eq (a := Units.mk0 _ h) (b := u)).mpr ⟨a,ha,hx⟩

theorem minimal (g : G) : ∃ x : H, rat x ≠ 0 ∧ proj x = g ∧
    ∀ y, rat y ≠ 0 → proj y = g → size x ≤ size y := by
  classical
  have h : ∃ n, ∃ x, rat x ≠ 0 ∧ proj x = g ∧ size x = n := by
    obtain ⟨x,h,e⟩ := integral g
    exact ⟨_,x,h,e,rfl⟩
  obtain ⟨x,hx,e,f⟩ := Nat.find_spec h
  exact ⟨x,hx,e,fun y hy ey => f.symm ▸ Nat.find_min' h ⟨y,hy,ey,rfl⟩⟩

end Pollock.Hurwitz
