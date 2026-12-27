module

public import Pollock.LocalNorm
public import Pollock.Orbit

/-! Local lifting for positive diagonal ternaries. The quantified finite test
    works with a precision fixed before the target valuation is known. -/
@[expose] public section
namespace Pollock.Companion
open Polynomial

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def Triple.F (g : Triple) {R : Type*} [CommSemiring R] (x y z : R) :=
  (g.a:R)*x^2 + (g.b:R)*y^2 + (g.c:R)*z^2

def eps (p : ℕ) : ℕ := if p = 2 then 3 else 1

def Test (g : Triple) (h n p m : ℕ) : Prop :=
  ∀ r : ℕ, r ≡ n [MOD p^m] →
    ∃ x y z : ℕ, r ≡ h * g.F x y z [MOD p^(m+1+eps p)]

def Represents (g : Triple) (h n : ℕ) (R : Type*) [CommSemiring R] : Prop :=
  ∃ x y z : R, (h:R)*g.F x y z = n

variable {p : ℕ} [Fact p.Prime]

theorem lift_two (u w : ℤ_[2]) (hu : PadicInt.toZMod u ≠ 0) :
    ∃ r : ℤ_[2], (u+2^3*w)*r^2 = u := by
  let t := u+2^3*w
  have ht : IsUnit t := by
    apply Lattice.unit_of_residue
    simp only [t,map_add,map_mul,map_pow,map_ofNat,show (2:ZMod 2) = 0 by decide,
      zero_pow (by decide : 3 ≠ 0),zero_mul,add_zero]
    exact hu
  let f : ℤ_[2][X] := C t*X^2-C u
  have val (x : ℤ_[2]) : aeval x f = t*x^2-u := by simp [f]
  have der : aeval (1:ℤ_[2]) (derivative f) = 2*t := by
    simp [f,derivative_pow]
    ring
  have two : ‖(2:ℤ_[2])‖ = 1/2 := by simpa [one_div] using (PadicInt.norm_p (p:=2))
  have h : ‖aeval (1:ℤ_[2]) f‖ < ‖aeval (1:ℤ_[2]) (derivative f)‖^2 := by
    rw [der,norm_mul,PadicInt.isUnit_iff.mp ht,two,val,one_pow,mul_one,
      show t-u = 2^3*w by unfold t;ring,norm_mul,norm_pow,two]
    linarith [PadicInt.norm_le_one w]
  obtain ⟨r,hr,_⟩ := hensels_lemma h
  rw [val] at hr
  exact ⟨r,sub_eq_zero.mp hr⟩

theorem lift_unit {a : ℕ} (ha : ¬p ∣ a) (w : ℤ_[p]) :
    ∃ r : ℤ_[p], ((a:ℤ_[p])+(p:ℤ_[p])^eps p*w)*r^2 = a := by
  have ne : PadicInt.toZMod (a:ℤ_[p]) ≠ 0 := by
    rw [map_natCast]; exact fun e => ha ((ZMod.natCast_eq_zero_iff a p).mp e)
  rcases (Fact.out : p.Prime).eq_two_or_odd with h|h
  · subst p
    simpa only [eps,ite_true,Nat.cast_ofNat] using lift_two _ w ne
  · have e : eps p = 1 := by unfold eps; rw [ite_eq_right (by omega)]
    have u : PadicInt.toZMod ((a:ℤ_[p])+(p:ℤ_[p])^eps p*w) =
        PadicInt.toZMod (a:ℤ_[p]) := by
      rw [e,pow_one,map_add,map_mul,map_natCast PadicInt.toZMod p,ZMod.natCast_self,zero_mul,add_zero]
    exact Lattice.lift_sq h _ _ (by rw [u];exact ne) 1 one_ne_zero (by rw [u,one_pow,mul_one])

theorem lift_power {e a n : ℕ} (ha : ¬ p ∣ a)
    (h : p^e*a ≡ n [MOD p^(e+eps p)]) :
    ∃ t : ℤ_[p], (n:ℤ_[p])*t^2 = (p^e*a:ℕ) := by
  obtain ⟨w,hw⟩ := h.dvd
  have eq := congrArg (Int.castRingHom ℤ_[p]) hw
  simp only [map_sub,map_mul,map_natCast,Int.coe_castRingHom] at eq
  push_cast at eq
  obtain ⟨t,ht⟩ := lift_unit ha (w:ℤ_[p])
  refine ⟨t,?_⟩
  push_cast
  rw [pow_add] at eq
  linear_combination t^2*eq + (p:ℤ_[p])^e*ht

theorem reduce_exponent (i m : ℕ) :
    ∃ d e : ℕ, i = 2*d+e ∧ e ≤ m+1 ∧ (e = i ∨ m ≤ e) := by
  by_cases h : i ≤ m+1
  · exact ⟨0,i,by omega,h,Or.inl rfl⟩
  · exact ⟨(i-m)/2,i-2*((i-m)/2),by omega,by omega,Or.inr (by omega)⟩

theorem from_test {g : Triple} {h n m : ℕ} (hn : 0 < n) (test : Test g h n p m) :
    Represents g h n ℤ_[p] := by
  obtain ⟨i,a,ha,hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p
    (Fact.out : Nat.Prime p).ne_one
  obtain ⟨d,e,he,le,ee⟩ := reduce_exponent i m
  have u : p^e*a ≡ n [MOD p^m] := by
    rcases ee with h|h
    · rw [h,hi]
    · rw [hi]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p h) _)).trans
        (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (show m ≤ i by omega)) _)).symm
  obtain ⟨x,y,z,hx⟩ := test (p^e*a) u
  obtain ⟨t,ht⟩ := lift_power ha (hx.of_dvd (Nat.pow_dvd_pow p (by omega)))
  let q := (p:ℤ_[p])^d*t
  refine ⟨q*x,q*y,q*z,?_⟩
  rw [hi,he]
  unfold Triple.F at *
  push_cast at ht ⊢
  unfold q
  rw [pow_add,pow_mul]
  linear_combination ((p:ℤ_[p])^d)^2*ht

end Pollock.Companion
