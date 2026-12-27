module

public import Pollock.Canonical.Primitive

/-! Select a common odd determinant for primitive columns at a finite
    set of places. Its remaining local factors are units. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Hurwitz Edges Finset

theorem place_ext : Function.Injective Place.p := by
  rintro ⟨p,_,_⟩ ⟨q,_,_⟩ h
  congr

theorem exceptions (x : Ad) :
    ∃ S : Finset Place, ∀ v : Place, v ∉ S → evalAt v.p x ∈ integralGroup v.p := by
  obtain ⟨k,h⟩ := x.property.2
  have t := Set.Finite.preimage (f := Place.p) (place_ext.injOn) (Set.finite_Iic k)
  refine ⟨t.toFinset,fun v e => h _ ?_⟩
  simpa [Set.Finite.mem_toFinset] using e

variable (S : Finset Place) (e : Place → ℕ)

def common := ∏ v ∈ S, v.p ^ e v

theorem common_pos : 0 < common S e := prod_pos (fun v _ => pow_pos v.prime.pos _)

theorem common_odd : common S e % 2 = 1 := by
  classical
  unfold common
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S h ih =>
    rw [prod_insert h,Nat.mul_mod,ih,Nat.pow_mod,v.odd]
    simp

theorem unit_else {v : Place} (h : v ∉ S) : IsUnit ((common S e:ℕ):ℤ_[v.p]) := by
  classical
  rw [common,Nat.cast_prod]
  apply Pollock.Lattice.unit_of_residue
  rw [map_prod,prod_ne_zero_iff]
  intro w hw
  rw [map_natCast,Nat.cast_pow]
  apply pow_ne_zero
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  intro t
  have b := place_ext ((Nat.prime_dvd_prime_iff_eq v.prime w.prime).mp t)
  exact h (b.symm ▸ hw)

theorem at_prime {v : Place} (h : v ∈ S) :
    ∃ a : ℤ_[v.p], IsUnit a ∧ ((common S e:ℕ):ℤ_[v.p]) = a*(v.p:ℤ_[v.p])^e v := by
  classical
  refine ⟨_,unit_else (S.erase v) e (notMem_erase _ _),?_⟩
  unfold common
  rw [← prod_erase_mul _ _ h,Nat.cast_mul,Nat.cast_pow]

theorem adjust {v : Place} {X : M ℤ_[v.p]} (h : X.det ≠ 0)
    {k a : ℤ_[v.p]} (u : IsUnit a) (f : k = a*(v.p:ℤ_[v.p])^X.det.valuation) :
    ∃ B : M ℤ_[v.p], IsUnit B.det ∧ (X*B).det = k := by
  let z := PadicInt.unitCoeff h
  let B : M ℤ_[v.p] := !![a*↑z⁻¹,0;0,1]
  have eq : B.det = a*↑z⁻¹ := by simp [B,Matrix.det_fin_two]
  refine ⟨B,by rw [eq];exact u.mul (z⁻¹).isUnit,?_⟩
  have t : X.det = z*(v.p:ℤ_[v.p])^X.det.valuation := PadicInt.unitCoeff_spec h
  rw [Matrix.det_mul,f,eq]
  calc
    _ = (z*(v.p:ℤ_[v.p])^X.det.valuation)*(a*↑z⁻¹) := congrArg (· * (a*↑z⁻¹)) t
    _ = (↑z * (↑z⁻¹:ℤ_[v.p])) * (a*(v.p:ℤ_[v.p])^X.det.valuation) := by ring
    _ = _ := by rw [Units.mul_inv,one_mul]

end Pollock.Canonical
