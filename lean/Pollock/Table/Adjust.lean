module

public import Pollock.Table.Reduce

/-! Correct one minimal term by a unit square. -/
@[expose] public section
namespace Pollock.Table
open Companion

variable {p n h a b c x y z u v w : ℕ} [Fact p.Prime]

theorem correct_unit (hu : ¬p ∣ u) (d : ℤ_[p]) :
    ∃ s : ℤ_[p], (u:ℤ_[p])*s^2 = u+(p:ℤ_[p])^eps p*d := by
  have unit : IsUnit (u:ℤ_[p]) := by
    apply Lattice.unit_of_residue
    rw [map_natCast]
    exact fun e => hu ((ZMod.natCast_eq_zero_iff u p).mp e)
  obtain ⟨r,hr⟩ := lift_unit hu d
  obtain ⟨k,hk⟩ := isUnit_iff_exists_inv.mp unit
  let s := ((u:ℤ_[p])+(p:ℤ_[p])^eps p*d)*r*k
  have e : r*s=1 := by
    unfold s
    rw [← hk]
    linear_combination k*hr
  refine ⟨s,?_⟩
  calc
    _ = (((u:ℤ_[p])+(p:ℤ_[p])^eps p*d)*r^2)*s^2 := by rw [hr]
    _ = _ := by rw [mul_assoc,← mul_pow,e,one_pow,mul_one]

theorem correct_term (q : Exact p h (a*x^2))
    (e : a*x^2+v+w ≡ n [MOD p^(h+eps p)]) :
    ∃ s : ℤ_[p], (a:ℤ_[p])*s^2+v+w = n := by
  obtain ⟨u,hu⟩ := q.1
  have unit : ¬p ∣ u := by
    intro dv
    apply q.2
    rw [hu,pow_succ]
    exact Nat.mul_dvd_mul_left _ dv
  obtain ⟨d,hd⟩ := e.dvd
  have eq := congrArg (Int.castRingHom ℤ_[p]) hd
  simp only [map_sub,map_mul,map_natCast,Int.coe_castRingHom] at eq
  push_cast at eq
  rw [pow_add] at eq
  have mul : (a:ℤ_[p])*x^2 = (p:ℤ_[p])^h*u := by exact_mod_cast hu
  obtain ⟨s,hs⟩ := correct_unit unit (d:ℤ_[p])
  exact ⟨x*s,by linear_combination -eq + (s^2 - 1)*mul + (p:ℤ_[p])^h*hs⟩

theorem accept (e : Ready p h n (a*x^2) (b*y^2) (c*z^2)) :
    Represents ⟨a,b,c⟩ 1 n ℤ_[p] := by
  obtain ⟨con,s|s|s⟩ := e
  · obtain ⟨i,t⟩ := correct_term s con
    refine ⟨i,y,z,?_⟩
    simpa [Triple.F] using t
  · rw [add_comm (a*x^2)] at con
    obtain ⟨j,t⟩ := correct_term s con
    refine ⟨x,j,z,?_⟩
    simpa [Triple.F,add_comm,add_assoc,add_left_comm] using t
  rw [add_comm _ (c*z^2),← add_assoc] at con
  obtain ⟨k,t⟩ := correct_term s con
  refine ⟨x,y,k,?_⟩
  simpa [Triple.F,add_comm,add_assoc,add_left_comm] using t

theorem solution (t : TestAt p n a b c) : Represents ⟨a,b,c⟩ 1 n ℤ_[p] := by
  obtain ⟨_,_,_,_,q⟩ := t
  exact accept q

end Pollock.Table
