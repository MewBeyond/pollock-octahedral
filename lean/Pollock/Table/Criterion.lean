module

public import Pollock.Table.Entries

/-! A sharp criterion for all 102 entries, without any covering premise. -/
@[expose] public section
noncomputable section
namespace Pollock.Table
open Gram Companion

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem single (a b c : ℕ) (h : (a,b,c) ∈ triples) (n : ℕ) :
    (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD 840*n]) ↔
    (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := by
  constructor
  · rintro ⟨x,y,z,eq⟩
    by_cases zero : n=0
    · exact ⟨0,0,0,by simp [zero]⟩
    have pos : 0 < n := by omega
    have en : (Triple.mk a b c).F x y z ≡ n [MOD 840*n] := eq
    apply natural _ _ _ n h pos
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl
    · simpa using Switch.single_place (p:=2) (by decide) pos en
    · simpa using Switch.single_place (p:=3) (by decide) pos en
    · simpa using Switch.single_place (p:=5) (by decide) pos en
    · simpa using Switch.single_place (p:=7) (by decide) pos en
  rintro ⟨x,y,z,rfl⟩
  exact ⟨x,y,z,Nat.ModEq.refl _⟩

def Uniform (C : ℕ) : Prop := ∀ a b c : ℕ, (a,b,c) ∈ triples → ∀ n : ℕ, 0 < n →
  (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD C*n]) → ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2

theorem further {C : ℕ} (h : Uniform (120*C)) : 7 ∣ C := by
  by_contra bad
  have test : ∀ i : Fin 7, i.val ≠ 0 → ∃ t : Fin 7,
      241*(1+120*i.val*t.val) % 840 = 1 := by decide +kernel
  obtain ⟨t,ht⟩ := test ⟨C%7,Nat.mod_lt _ (by decide)⟩
    (fun e => bad (Nat.dvd_of_mod_eq_zero e))
  let m := 241*(1+120*C*t.val)
  have r : m ≡ 1 [MOD 840] := by
    have eq : 120*C ≡ 120*(C%7) [MOD 840] := by
      exact (Nat.mod_modEq C 7).symm.mul_left' 120
    exact (((eq.mul_right t.val).add_left 1).mul_left 241).trans ht
  have mem : (1,21,21) ∈ triples := by decide +kernel
  have rep : ∃ x y z : ℕ, m = 1*x^2+21*y^2+21*z^2 := by
    apply (single _ _ _ mem m).mp
    refine ⟨m,0,0,?_⟩
    simpa [sq] using r.mul_right' m
  have lift : m ≡ 241 [MOD (120*C)*241] := by
    rw [show m = (120*C)*241*t.val+241 by unfold m;ring]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (120*C*241) t.val)).add_right 241
      |>.trans (by rw [zero_add])
  obtain ⟨x,y,z,eq⟩ := rep
  rw [eq] at lift
  obtain ⟨i,j,k,f⟩ := h _ _ _ mem _ (by decide) ⟨x,y,z,lift⟩
  have s := congrArg (Nat.cast : ℕ → ℤ) f
  push_cast at s
  have := sq7 i
  omega

theorem optimal (C : ℕ) : Uniform C ↔ 840 ∣ C := by
  constructor
  · intro h
    have d : Switch.Uniform C := fun a b c ha => h a b c (old_part ha)
    obtain ⟨k,rfl⟩ := (Switch.optimal C).mp d
    exact mul_dvd_mul_left 120 (further h)
  intro d a b c mem n _ loc
  obtain ⟨x,y,z,e⟩ := loc
  exact (single a b c mem n).mp ⟨x,y,z,e.of_dvd (mul_dvd_mul_right d n)⟩

end Pollock.Table
