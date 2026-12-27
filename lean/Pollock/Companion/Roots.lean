module

public import Pollock.Companion.Digits

/-! Splitting the normalized cubic over the 3-adic integers.
    The three coordinates can be lifted independently once the
    common digits used in the profile tests have been fixed. -/
@[expose] public section
namespace Pollock.Companion
open Polynomial

def phi {A : Type*} [CommRing A] (L H σ x : A) :=
  3*L + (σ+6*H^2)*x - 6*H*x^2 + 2*x^3

theorem mod_iff {x : ℤ_[3]} : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

theorem three_root (L H σ a : ℤ_[3]) (hs : PadicInt.toZMod σ = 1) :
    ∃! x : ℤ_[3], phi L H σ x = 0 ∧ PadicInt.toZMod x = PadicInt.toZMod a := by
  let F : ℤ_[3][X] := C (3*L)+C (σ+6*H^2)*X-C (6*H)*X^2+C (2:ℤ_[3])*X^3
  have val (x : ℤ_[3]) : aeval x F = phi L H σ x := by simp [F,phi]
  have der : aeval a (derivative F) = σ+6*H^2-12*H*a+6*a^2 := by
    simp [F,derivative_pow]
    ring
  have u : IsUnit (aeval a (derivative F)) := by
    apply Lattice.unit_of_residue
    rw [der]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hs,show (6:ZMod 3) = 0 by decide,
      show (12:ZMod 3) = 0 by decide,zero_mul,add_zero,sub_zero]
    exact one_ne_zero
  have power : ∀ x : ZMod 3, x+2*x^3 = 0 := by decide
  have d : ‖aeval a (derivative F)‖ = 1 := PadicInt.isUnit_iff.mp u
  have h : ‖aeval a F‖ < ‖aeval a (derivative F)‖^2 := by
    rw [d,one_pow,← mod_iff,val]
    simp only [phi,map_add,map_sub,map_mul,map_pow,map_ofNat,hs,
      show (6:ZMod 3) = 0 by decide,show (3:ZMod 3) = 0 by decide,
      zero_mul,add_zero,sub_zero,zero_add,one_mul]
    exact power _
  obtain ⟨x,hx,near,_,unique⟩ := hensels_lemma h
  have eq (z : ℤ_[3]) : PadicInt.toZMod z = PadicInt.toZMod a ↔
      ‖z-a‖ < ‖aeval a (derivative F)‖ := by
    rw [d,← mod_iff,map_sub,sub_eq_zero]
  refine ⟨x,⟨(val x).symm.trans hx,(eq _).mpr near⟩,?_⟩
  exact fun z hz => unique z ((val z).trans hz.1) ((eq _).mp hz.2)

theorem distinct_roots (L H σ : ℤ_[3]) (hs : IsUnit σ) (hσ : ∃ u, σ = u^2) :
    ∃ x y z : ℤ_[3], phi L H σ x = 0 ∧ phi L H σ y = 0 ∧ phi L H σ z = 0 ∧
      PadicInt.toZMod x = 0 ∧ PadicInt.toZMod y = 1 ∧ PadicInt.toZMod z = 2 := by
  have h : PadicInt.toZMod σ = 1 := by
    have ne := (hs.map PadicInt.toZMod).ne_zero
    obtain ⟨u,rfl⟩ := hσ
    rw [map_pow] at ne ⊢
    exact (by decide : ∀ a : ZMod 3, a^2 ≠ 0 → a^2 = 1) _ ne
  obtain ⟨x,⟨hx,a⟩,_⟩ := three_root L H σ 0 h
  obtain ⟨y,⟨hy,b⟩,_⟩ := three_root L H σ 1 h
  obtain ⟨z,⟨hz,c⟩,_⟩ := three_root L H σ 2 h
  exact ⟨x,y,z,hx,hy,hz,by simpa using a,by simpa using b,by simpa only [map_ofNat] using c⟩

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
variable {L H σ x y z : A}

omit [CharZero A] in
theorem difference (hx : phi L H σ x = 0) (hy : phi L H σ y = 0) (ne : x ≠ y) :
    σ + 6*H^2 - 6*H*(x+y) + 2*(x^2+x*y+y^2) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  unfold phi at hx hy
  linear_combination hx - hy

theorem recover (hx : phi L H σ x = 0) (hy : phi L H σ y = 0)
    (hz : phi L H σ z = 0) (n : x ≠ y) (m : x ≠ z) (e : y ≠ z) :
    x+y+z = 3*H ∧ σ = 2*(x*y+y*z+z*x)-6*H^2 ∧ 3*L = -2*x*y*z := by
  have a := difference hx hy n
  have b := difference hx hz m
  have h : x+y+z = 3*H := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:A) ≠ 0) (sub_ne_zero.mpr e))
    linear_combination a - b
  have s : σ = 2*(x*y+y*z+z*x)-6*H^2 := by
    linear_combination a - 2*(x+y)*h
  unfold phi at hx
  exact ⟨h,s,by linear_combination hx - x*s - 2*x^2*h⟩

end Pollock.Companion
