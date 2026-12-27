module

public import Pollock.Rotation
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Finite.Basic

/-! Every odd local unit is the reduced norm of an explicit rotation
    preserving the diagonal lattice. -/
@[expose] public section
noncomputable section
namespace Pollock.Lattice
open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem unit_of_residue {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra e
  have he : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := e
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at he
  exact h he

theorem odd_unit (h : p%2 = 1) : (2 : ZMod p) ≠ 0 := by
  intro e
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp hd
  omega

theorem lift_sq (hp : p%2 = 1) (a u : ℤ_[p]) (ha : PadicInt.toZMod a ≠ 0)
    (x : ZMod p) (hx : x ≠ 0) (he : PadicInt.toZMod a*x^2 = PadicInt.toZMod u) :
    ∃ z : ℤ_[p], a*z^2 = u := by
  let f : ℤ_[p][X] := C a*X^2 - C u
  let w : ℤ_[p] := x.val
  have hw : PadicInt.toZMod w = x := by rw [show w = x.val by rfl,map_natCast,ZMod.natCast_zmod_val]
  have ev (z : ℤ_[p]) : aeval z f = a*z^2-u := by simp [f]
  have dv : aeval w (derivative f) = 2*a*w := by
    simp [f,derivative_pow]
    ring
  have d : IsUnit (2*a*w) := by
    apply unit_of_residue
    rw [map_mul,map_mul,map_ofNat,hw]
    exact mul_ne_zero (mul_ne_zero (odd_unit hp) ha) hx
  have e : a*w^2-u ∈ RingHom.ker PadicInt.toZMod := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_pow,hw,he,sub_self]
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at e
  have norm : ‖aeval w f‖ < ‖aeval w (derivative f)‖^2 := by
    rw [ev,dv,PadicInt.isUnit_iff.mp d,one_pow,PadicInt.norm_lt_one_iff_dvd]
    exact e
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  rw [ev] at hz
  exact ⟨z,sub_eq_zero.mp hz⟩

theorem binary_unit (hp : p%2 = 1) (a u : ℤ_[p]) (ha : PadicInt.toZMod a ≠ 0)
    (hu : IsUnit u) : ∃ r z : ℤ_[p], r^2 + a*z^2 = u := by
  let m := PadicInt.toZMod u
  have du : m ≠ 0 := (hu.map PadicInt.toZMod).ne_zero
  have odd : Fintype.card (ZMod p) % 2 = 1 := by rw [ZMod.card]; exact hp
  obtain ⟨y,x,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_C_mul_X_pow 2 ha) (degree_X_pow_sub_C two_pos m) odd
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub] at h
  by_cases e : x = 0
  · have hh : PadicInt.toZMod a*y^2 = m := by simpa [e,sub_eq_add_neg] using
      (show PadicInt.toZMod a*y^2+x^2 = m by linear_combination h)
    have hy : y ≠ 0 := by intro ey; rw [ey,zero_pow (by decide),mul_zero] at hh; exact du hh.symm
    obtain ⟨z,hz⟩ := lift_sq hp a u ha y hy hh
    exact ⟨0,z,by simp [hz]⟩
  · let w : ℤ_[p] := y.val
    have hw : PadicInt.toZMod w = y := by
      rw [show w = y.val by rfl,map_natCast,ZMod.natCast_zmod_val]
    have he : PadicInt.toZMod (1:ℤ_[p])*x^2 = PadicInt.toZMod (u-a*w^2) := by
      rw [map_one,one_mul,map_sub,map_mul,map_pow,hw]
      change x^2 = m - _
      linear_combination h
    obtain ⟨r,hr⟩ := lift_sq hp 1 _ (by rw [map_one]; exact one_ne_zero) x e he
    rw [one_mul] at hr
    exact ⟨r,w,by rw [hr,sub_add_cancel]⟩

/-- The norm coefficients 494, 390 and 285 have no common prime divisor. -/
theorem odd_rotations (hp : p%2 = 1) (u : ℤ_[p]) (hu : IsUnit u) :
    ∃ (a : ℤ_[p]) (w : V ℤ_[p]), nrd a w = u ∧ Stable w := by
  by_cases h : PadicInt.toZMod (494:ℤ_[p]) ≠ 0
  · obtain ⟨a,x,hx⟩ := binary_unit hp _ u h hu
    exact ⟨a,axes x 0 0,by simp [nrd,axes_norm,hx],stable_axes _ _ _⟩
  push Not at h
  by_cases k : PadicInt.toZMod (390:ℤ_[p]) ≠ 0
  · obtain ⟨a,y,hy⟩ := binary_unit hp _ u k hu
    exact ⟨a,axes 0 y 0,by simp [nrd,axes_norm,hy],stable_axes _ _ _⟩
  push Not at k
  have l : PadicInt.toZMod (285:ℤ_[p]) ≠ 0 := by
    intro e
    rw [map_ofNat] at h k e
    apply one_ne_zero (α := ZMod p)
    linear_combination 11*(4*h-5*k) - e
  obtain ⟨a,z,hz⟩ := binary_unit hp _ u l hu
  exact ⟨a,axes 0 0 z,by simp [nrd,axes_norm,hz],stable_axes _ _ _⟩

end Pollock.Lattice
