module

public import Pollock.Cusp.Rows
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! Primitive bottom rows lift to integral matrices of determinant one.
    We prescribe a positive lower left entry even for the class of zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open scoped MatrixGroups
open Matrix

namespace Row

variable {N d : ℕ}

def left (r : Bottom N d) : ZMod N := r.1.val
def right (r : Bottom N d) : ZMod N := r.2.val

theorem ext {r s : Bottom N d} (h : left r = left s) (k : right r = right s) : r = s := by
  have inj {a b : ℕ} (ha : a < N) (hb : b < N)
      (e : (a : ZMod N) = (b : ZMod N)) : a = b := by
    simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val e
  exact Prod.ext (Subtype.ext (inj r.1.property.1 s.1.property.1 h))
    (Subtype.ext (inj r.2.property.1 s.2.property.1 k))

theorem divides (r : Bottom N d) : d ∣ N := by
  rw [← r.1.property.2]
  exact Nat.gcd_dvd_left _ _

theorem lift_right (r : Bottom N d) {c : ℕ} (hc : 0 < c) (he : N.gcd c = d) :
    ∃ y : ℕ, (y:ZMod N) = right r ∧ y.Coprime c := by
  let : NeZero c := ⟨hc.ne'⟩
  have hd : d ∣ c := he ▸ Nat.gcd_dvd_right N c
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime r.2.val r.2.property.2.symm)
  have h : r.2.val ≡ u.val.val [MOD N.gcd c] := by
    rw [he,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_val,← ZMod.unitsMap_val hd,hu]
    rfl
  obtain ⟨y,hy,hc'⟩ := Nat.chineseRemainder' h
  exact ⟨y,by rw [right,ZMod.natCast_eq_natCast_iff]; exact hy,
    hc'.gcd_eq.trans (ZMod.val_coe_unit_coprime u)⟩

structure Lift (r : Bottom N d) where
  c : ℕ
  pos : 0 < c
  A : SL(2, ℤ)
  lower : A 1 0 = c
  fst : (A 1 0 : ZMod N) = left r
  snd : (A 1 1 : ZMod N) = right r

theorem exists_lift [NeZero N] (r : Bottom N d) : Nonempty (Lift r) := by
  let c := r.1.val + N
  have hc : 0 < c := Nat.add_pos_right _ (NeZero.pos N)
  have he : N.gcd c = d := by simp only [c,Nat.gcd_add_self_right,r.1.property.2]
  obtain ⟨y,hy,co⟩ := lift_right r hc he
  obtain ⟨a,b,h⟩ := co.isCoprime
  let A : SL(2, ℤ) := ⟨!![a,-b;(c:ℤ),y],by
    simp only [det_fin_two,of_apply,cons_val_zero,cons_val_one]
    linear_combination h⟩
  refine ⟨c,hc,A,rfl,?_,?_⟩
  · change ((c:ℤ) : ZMod N) = _
    simp [c,left]
  · change ((y:ℤ) : ZMod N) = _
    simpa only [Int.cast_natCast] using hy

theorem det_mod (M : SL(2, ℤ)) (N : ℕ) :
    (M 0 0 : ZMod N)*M 1 1-M 0 1*M 1 0 = 1 := by
  have h := M.property
  rw [det_fin_two] at h
  rw [← Int.cast_mul,← Int.cast_mul,← Int.cast_sub,h,Int.cast_one]

theorem Lift.gcd {r : Bottom N d} (p : Lift r) : p.c.gcd N = d := by
  have h := p.fst
  rw [p.lower,Int.cast_natCast,left,ZMod.natCast_eq_natCast_iff] at h
  exact h.gcd_eq.trans ((Nat.gcd_comm _ _).trans r.1.property.2)

theorem Lift.unit {r : Bottom N d} (p : Lift r) : IsUnit (p.A 0 0 : ZMod p.c) := by
  have h := det_mod p.A p.c
  rw [p.lower,Int.cast_natCast,ZMod.natCast_self,mul_zero,sub_zero] at h
  exact ⟨⟨_,_,h,(mul_comm _ _).trans h⟩,rfl⟩

theorem unimodular [NeZero N] (r : Bottom N d) : ∃ a b : ZMod N, a*right r-b*left r = 1 := by
  obtain ⟨p⟩ := exists_lift r
  exact ⟨p.A 0 0,p.A 0 1,by rw [← p.fst,← p.snd]; exact det_mod _ _⟩

end Row
end Pollock.Waibel
