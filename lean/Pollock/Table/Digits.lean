module

public import Pollock.Table.Window
public import Pollock.Table.Adjust
public import Pollock.Table.Criterion

/-! A bounded search equivalent to the 102 representation problems. -/
@[expose] public section
namespace Pollock.Table
open Companion Gram

variable {p n m v a b c x y z : ℕ} [Fact p.Prime]

theorem exact_order (hn : n ≠ 0) : Exact p (orderAt p n) n := by
  rw [order_eq hn]
  exact ⟨(multiplicity_dvd_iff_le hn).mpr le_rfl,
    fun e => (Nat.lt_succ_self _).not_ge ((multiplicity_dvd_iff_le hn).mp e)⟩

theorem order_of_exact (t : Exact p v m) : m ≠ 0 ∧ orderAt p m = v := by
  have u : m ≠ 0 := fun e => t.2 (e.symm ▸ dvd_zero _)
  refine ⟨u,?_⟩
  have lo := (multiplicity_dvd_iff_le u).mp t.1
  have hi := mt (multiplicity_dvd_iff_le u).mpr t.2
  rw [order_eq u]
  omega

theorem of_residue (hp : p ∈ Places) (hn : n ≠ 0)
    (e : a*x^2+b*y^2+c*z^2 ≡ n [MOD p^(orderAt p n+eps p)]) :
    TestAt p n a b c := by
  obtain ⟨ne,o⟩ := order_of_exact (exact_congr e.symm (exact_order hn))
  obtain ⟨t,i,j,k,u⟩ := detect (a:=a) (b:=b) (c:=c) (x:=x) (y:=y) (z:=z) hp ne rfl
  refine ⟨t,i,j,k,?_⟩
  dsimp only at u ⊢
  rw [o] at u
  exact ⟨u.1.trans (e.of_dvd (Nat.pow_dvd_pow p (by omega))),u.2⟩

theorem local_iff (hp : p ∈ Places) (hn : n ≠ 0) :
    TestAt p n a b c ↔ Represents ⟨a,b,c⟩ 1 n ℤ_[p] := by
  refine ⟨solution,?_⟩
  rintro ⟨i,j,k,u⟩
  let e := orderAt p n + eps p
  let r := PadicInt.toZModPow (p:=p) e
  have v := congrArg r u
  rw [Nat.cast_one,one_mul] at v
  simp only [Triple.F, map_add,map_mul,map_natCast,map_pow] at v
  apply of_residue (x:=(r i).val) (y:=(r j).val) (z:=(r k).val) hp hn
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  exact v

def pass (a b c n : ℕ) : Prop := n = 0 ∨ ∀ p ∈ Places, TestAt p n a b c

instance (a b c n : ℕ) : Decidable (pass a b c n) := by
  unfold pass
  infer_instance

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem bounded (a b c : ℕ) (f : (a,b,c) ∈ triples) (n : ℕ) :
    pass a b c n ↔ ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := by
  constructor
  · rintro (rfl|hp)
    · exact ⟨0,0,0,by simp⟩
    by_cases h : n=0
    · exact ⟨0,0,0,by simp [h]⟩
    apply natural _ _ _ n f (Nat.pos_of_ne_zero h)
    intro p hmem
    simp at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    · simpa using approximate (solution (hp 2 (by decide)))
    · simpa using approximate (solution (hp 3 (by decide)))
    · simpa using approximate (solution (hp 5 (by decide)))
    · simpa using approximate (solution (hp 7 (by decide)))
  rintro ⟨x,y,z,s⟩
  by_cases h : n=0
  · exact Or.inl h
  right
  intro p member
  have pr : p.Prime := by simp [Places] at member;rcases member with rfl|rfl|rfl|rfl <;> decide
  let : Fact p.Prime := ⟨pr⟩
  exact detect member h s.symm

theorem count_bound :
    (Places.map fun p => (eps p+2)*(width p)^3).sum = 432 := by decide

end Pollock.Table
