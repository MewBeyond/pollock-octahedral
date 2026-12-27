module

public import Pollock.Circuit.Homothety
public import Pollock.Circuit.Target

/-! Fix the prescribed determinant at one prime without introducing
    content anywhere else. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Orbit.Split Matrix

def away (p : ℕ) (q : Element) := ∀ r : ℕ, r.Prime → r ≠ p → ¬Common r q

def extend (v : Place) (q : Element) := prod (Hurwitz.scalar v.p) q

variable {q : Element} (v : Place)

theorem extend_rat (q : Element) :
    rat (extend v q) = (v.p:ℚ) • rat q := by
  rw [extend,rat_prod,rat_scalar,Int.cast_natCast,← Quaternion.coe_natCast,
    Quaternion.coe_mul_eq_smul]

theorem extend_nonzero (h : rat q ≠ 0) : rat (extend v q) ≠ 0 := by
  rw [extend_rat]
  exact smul_ne_zero (Nat.cast_ne_zero.mpr v.prime.ne_zero) h

theorem extend_proj (h : rat q ≠ 0) : proj (extend v q) = proj q :=
  (proj_eq (extend_nonzero _ h) h).mpr ⟨v.p,Nat.cast_ne_zero.mpr v.prime.ne_zero,extend_rat _ _⟩

theorem extend_mat (D : Base) (q : Element) :
    mat D (extend v q) v = (v.p:ℤ_[v.p]) • mat D q v := by
  rw [extend,mat,mat,image_prod,image_scalar,Matrix.smul_mul,one_mul]

theorem extend_away (h : primitive q) : away v.p (extend v q) := by
  intro r pr e hc
  have nd : ¬(r:ℤ) ∣ v.p := by
    rw [Int.natCast_dvd_natCast]
    exact mt (Nat.prime_dvd_prime_iff_eq pr v.prime).mp e
  have dr (x : ℤ) (d : (r:ℤ) ∣ v.p*x) : (r:ℤ) ∣ x :=
    ((Nat.prime_iff_prime_int.mp pr).dvd_or_dvd d).resolve_left nd
  apply h.2 _ pr
  simp [extend,prod,Hurwitz.scalar,Common] at hc
  exact ⟨dr _ hc.1,dr _ hc.2.1,dr _ hc.2.2.1,dr _ hc.2.2.2⟩

theorem represent (D : Base) (h : primitive q) (Y : M ℤ_[v.p])
    (hd : Y.det = (v.p:ℤ_[v.p])^2) (hy : hom (v := v) (mat D q v) Y) :
    ∃ x, rat x ≠ 0 ∧ proj x = proj q ∧ away v.p x ∧ sameBasis (v := v) (mat D x v) Y := by
  rcases primitive_options (Columns.nonzero D h v) hd hy with e|e
  · exact ⟨q,h.1,rfl,fun r pr _ => h.2 r pr,e⟩
  exact ⟨extend v q,extend_nonzero _ h.1,extend_proj _ h.1,extend_away _ h,by rwa [extend_mat]⟩

theorem simple_part (D : Base) {Y : M ℤ_[v.p]} (hd : Y.det = (v.p:ℤ_[v.p])^2)
    (h : sameBasis (v := v) (mat D q v) Y) :
    ∃ k : ℕ, size q = k*v.p^2 ∧ ¬v.p ∣ k := by
  obtain ⟨B,hu,e⟩ := h
  rw [← e,det_mul,mat,image_det] at hd
  have a : (v.p:ℤ_[v.p])^2 ∣ (size q:ℤ_[v.p]) := by
    obtain ⟨t,ht⟩ := hu.exists_right_inv
    exact ⟨t,by rw [← hd,mul_assoc,ht,mul_one]⟩
  obtain ⟨k,hk⟩ := Orbit.Hermite.natural a
  refine ⟨k,hk.trans (mul_comm _ _),?_⟩
  rw [hk,Nat.cast_mul,Nat.cast_pow,mul_assoc] at hd
  have h₁ : (k:ℤ_[v.p])*B.det = 1 := mul_left_cancel₀
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr v.prime.ne_zero)) (by rw [mul_one];exact hd)
  intro hk'
  have t := congrArg (PadicInt.toZMod : ℤ_[v.p] →+* ZMod v.p) h₁
  rw [map_mul,map_natCast,(ZMod.natCast_eq_zero_iff ..).mpr hk',zero_mul,map_one] at t
  exact zero_ne_one t

theorem regular_away {p : ℕ} (D : Base) (h : away p q) (ne : v.p ≠ p) :
    Columns.red v (mat D q v) ≠ 0 := by
  rw [Columns.mod_mat]
  intro a
  exact h _ v.prime ne (by
    simpa only [Common,ZMod.intCast_zmod_eq_zero_iff_dvd] using image_injective _ _ a)

end Pollock.Circuit
