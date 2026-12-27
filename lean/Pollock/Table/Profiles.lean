module

public import Pollock.Table.Digits
public import Pollock.Companion.Partial

/-! A second way of checking a complete local profile, including all lifts. -/
@[expose] public section
namespace Pollock.Table
open Companion

variable {g : Triple} {h n p m k : ℕ} [Fact p.Prime]

def scaled (g : Triple) (h : ℕ) : Triple := ⟨h*g.a,h*g.b,h*g.c⟩

theorem scaled_eq {R : Type*} [CommSemiring R] (g : Triple) (h : ℕ) (x y z : R) :
    (scaled g h).F x y z = (h:R)*g.F x y z := by
  simp only [scaled,Triple.F,Nat.cast_mul]
  ring

theorem reduce_local (rep : Represents (scaled g h) 1 n ℤ_[p]) (l : ℕ) :
    ∃ i j k : Fin (p^l), n ≡ h * g.F i.val j.val k.val [MOD p^l] := by
  obtain ⟨x,y,z,e⟩ := rep
  rw [Nat.cast_one,one_mul,scaled_eq] at e
  let r := PadicInt.toZModPow (p:=p) l
  have v := congrArg r e
  refine ⟨⟨(r x).val,ZMod.val_lt _⟩,⟨(r y).val,ZMod.val_lt _⟩,⟨(r z).val,ZMod.val_lt _⟩,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Triple.F,map_add,map_mul,map_natCast,map_pow] at v
  simp only [Triple.F,Nat.cast_id,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val]
  exact v.symm

theorem profile_iff (hp : p ∈ Places) (hk : k ≤ m) :
    Profile g h n p m k ↔
      ∀ r : Fin (p^(m+1+eps p)), r.val ≡ n [MOD p^k] → r.val ≠ 0 →
        TestAt p r.val (h*g.a) (h*g.b) (h*g.c) := by
  have pos := (Fact.out : p.Prime).pos
  constructor
  · intro H r hr ne
    obtain ⟨x,y,z,u⟩ := from_test (Nat.pos_of_ne_zero ne) (Check.test pos (H.direct hk hr))
    apply (local_iff hp ne).mpr
    refine ⟨x,y,z,?_⟩
    change (1:ℕ) * (scaled g h).F x y z = (r.val:ℤ_[p])
    rwa [Nat.cast_one,one_mul,scaled_eq]
  intro H r hr
  apply reduce_local
  by_cases zero : r.val=0
  · exact ⟨0,0,0,by simp [Triple.F,zero]⟩
  exact solution (H r hr zero)

end Pollock.Table
