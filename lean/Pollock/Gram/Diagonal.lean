module

public import Pollock.Gram.Local
public import Pollock.Companion.Regular

/-! Translating the p-adic formulation into integral approximations. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
open Pollock.Companion

def diag (f : Triple) : G := ⟨f.a,f.b,f.c,0,0,0⟩

variable {f : Triple} {n p : ℕ}

theorem approximate [Fact p.Prime] (rep : Represents f 1 n ℤ_[p]) :
    Approx (diag f) p n := by
  intro k
  obtain ⟨x,y,z,h⟩ := rep
  rw [Nat.cast_one,one_mul] at h
  let r := PadicInt.toZModPow (p:=p) k
  have eq := congrArg r h
  simp only [Triple.F,map_add,map_mul,map_natCast,map_pow] at eq
  refine ⟨⟨(r x).cast,(r y).cast,(r z).cast⟩,?_⟩
  rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff]
  simpa only [G.q,diag,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_zero,zero_mul,add_zero,mul_zero,ZMod.intCast_zmod_cast] using eq

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem diagonal (r : Regular (diag f)) : Companion.Regular f := by
  intro n hn loc
  have a : Local (diag f) n := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · simpa using approximate (loc 2)
    · simpa using approximate (loc 3)
    · simpa using approximate (loc 5)
  obtain ⟨s,h⟩ := r n (by omega) a
  exact ⟨s.a,s.b,s.c,by simpa [G.q,diag,Triple.F] using h⟩

end Pollock.Gram
