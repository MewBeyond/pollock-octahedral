module

public import Pollock.Table.Six
public import Pollock.Switch.Optimal

/-! Positive ternary diagonal forms in Table I of Jones and Pall.
This verifies the entries and does not classify the forms outside the list. -/
@[expose] public section
noncomputable section
namespace Pollock.Table
open Gram Companion

def six : List Triple := [⟨1,1,21⟩,⟨1,21,21⟩,⟨1,9,21⟩,⟨3,7,63⟩,⟨3,3,7⟩,⟨3,7,7⟩]

def entries : List Triple := Companion.forms ++ [⟨1,12,36⟩] ++ six

def triples : List (ℕ × ℕ × ℕ) := entries.map fun f => (f.a,f.b,f.c)

theorem count : entries.length = 102 ∧ entries.Nodup := by decide +kernel

theorem old_part : Switch.triples ⊆ triples := by
  intro t ht
  simp only [triples,entries,List.map_append,List.mem_append]
  exact Or.inl (Or.inl ht)

theorem additions : ∀ f ∈ six, Holds (diag f) := by
  simp only [six,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨principal,reg_1_21_21,reg_1_9_21,reg_3_7_63,reg_3_3_7,reg_3_7_7⟩

def FourPlaces (A : G) := ∀ n : ℤ, 0 < n →
  (∀ p ∈ ([2,3,5,7] : List ℤ), Approx A p n) → ∃ v, A.q v = n

theorem from_three {A : G} (h : Gram.Regular A) : FourPlaces A := by
  intro n hn loc
  exact h _ hn fun p hp => loc p (by simp at hp ⊢;tauto)

theorem verified : ∀ f ∈ entries, FourPlaces (diag f) := by
  intro f hf
  simp only [entries,List.mem_append,List.mem_singleton] at hf
  rcases hf with (h|rfl)|h
  · exact from_three (Switch.three_places f h)
  · exact from_three Switch.reg_1_12_36
  intro n hn loc
  exact additions f h n hn fun p hp => loc p (by simp at hp ⊢;tauto)

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Positive targets represented over all local integer rings are represented over ℤ. -/
theorem regular : ∀ f ∈ entries, Companion.Regular f := by
  intro f hf n hn loc
  have t : ∀ p ∈ ([2,3,5,7] : List ℤ), Approx (diag f) p n := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · simpa using approximate (loc 2)
    · simpa using approximate (loc 3)
    · simpa using approximate (loc 5)
    · simpa using approximate (loc 7)
  obtain ⟨s,e⟩ := verified f hf _ (by omega) t
  exact ⟨s.a,s.b,s.c,by simpa [G.q,diag,Triple.F] using e⟩

theorem natural (a b c n : ℕ) (h : (a,b,c) ∈ triples) (hn : 0 < n)
    (loc : ∀ p ∈ ([2,3,5,7] : List ℤ), Approx (diag ⟨a,b,c⟩) p n) :
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := by
  obtain ⟨⟨u,v,w⟩,hf,e⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  obtain ⟨s,t⟩ := verified _ hf _ (by omega) loc
  refine ⟨s.a.natAbs,s.b.natAbs,s.c.natAbs,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [diag,G.q,zero_mul,add_zero,mul_zero,sq_abs] using t.symm

theorem at_powers (a b c : ℕ) (h : (a,b,c) ∈ triples) (n : ℕ)
    (loc : ∀ p ∈ ([2,3,5,7] : List ℕ), ∀ k : ℕ,
      ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD p^k]) :
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := by
  by_cases zero : n=0
  · exact ⟨0,0,0,by simp [zero]⟩
  have ap (p : ℕ) (hp : p ∈ ([2,3,5,7] : List ℕ)) : Approx (diag ⟨a,b,c⟩) p n := by
    intro k
    obtain ⟨x,y,z,s⟩ := loc p hp k
    have t := Int.natCast_modEq_iff.mpr s
    push_cast at t
    exact ⟨⟨x,y,z⟩,by simpa only [diag,G.q,zero_mul,add_zero,mul_zero] using t⟩
  apply natural _ _ _ n h (by omega)
  intro p hp
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl
  · simpa using ap 2 (by decide)
  · simpa using ap 3 (by decide)
  · simpa using ap 5 (by decide)
  · simpa using ap 7 (by decide)

theorem equivalent (a b c : ℕ) (h : (a,b,c) ∈ triples) (n : ℕ) :
    (∀ d : ℕ, 0 < d → ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD d]) ↔
    (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := by
  constructor
  · intro loc
    apply at_powers _ _ _ h
    intro p hp k
    have pos : 0 < p := by simp at hp;omega
    exact loc _ (by positivity)
  rintro ⟨x,y,z,rfl⟩ d _
  exact ⟨x,y,z,Nat.ModEq.refl _⟩

end Pollock.Table
