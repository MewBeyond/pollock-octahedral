module

public import Pollock.Switch.Verified

/-! All moduli, nonnegative coordinates and the zero endpoint in the elementary formulation. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

set_option maxRecDepth 4096 in
theorem three_places : ∀ f ∈ Companion.forms, Regular (diag f) := by
  simp only [Companion.forms,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨reg_1_1_1,reg_1_1_2,reg_1_1_3,reg_1_1_4,reg_1_1_5,
    reg_1_1_6,reg_1_1_8,reg_1_1_9,reg_1_1_12,proved_1_1_16,
    reg_1_1_24,reg_1_2_2,reg_1_2_3,reg_1_2_4,reg_1_2_5,
    reg_1_2_6,reg_1_2_8,reg_1_2_10,reg_1_2_16,proved_1_2_32,
    reg_1_3_3,reg_1_3_4,reg_1_3_6,reg_1_3_9,reg_1_3_10,
    reg_1_3_12,reg_1_3_18,reg_1_3_30,reg_1_3_36,reg_1_4_4,
    reg_1_4_6,reg_1_4_8,reg_1_4_12,proved_1_4_16,reg_1_4_24,
    reg_1_4_36,reg_1_5_5,reg_1_5_8,reg_1_5_10,reg_1_5_25,
    reg_1_5_40,reg_1_6_6,reg_1_6_9,reg_1_6_16,reg_1_6_18,
    reg_1_6_24,reg_1_8_8,reg_1_8_16,reg_1_8_24,proved_1_8_32,
    reg_1_8_40,proved_1_8_64,reg_1_9_9,reg_1_9_12,reg_1_9_24,
    reg_1_10_30,reg_1_12_12,reg_1_16_16,reg_1_16_24,reg_1_16_48,
    reg_1_24_24,reg_1_24_72,reg_1_40_120,reg_1_48_144,reg_2_2_3,
    reg_2_3_3,reg_2_3_6,reg_2_3_8,reg_2_3_9,reg_2_3_12,
    reg_2_3_18,reg_2_3_48,reg_2_5_6,reg_2_5_10,reg_2_5_15,
    reg_2_6_9,reg_2_6_15,reg_3_3_4,reg_3_3_8,reg_3_4_4,
    reg_3_4_12,reg_3_4_36,reg_3_8_8,reg_3_8_12,reg_3_8_24,
    reg_3_8_48,reg_3_8_72,reg_3_10_30,reg_3_16_48,reg_3_40_120,
    reg_5_6_15,reg_5_8_24,reg_5_8_40,reg_8_9_24,reg_8_15_24⟩

def triples : List (ℕ × ℕ × ℕ) := Companion.forms.map fun f => (f.a,f.b,f.c)

theorem at_powers (a b c : ℕ) (h : (a,b,c) ∈ triples) (n : ℕ)
    (loc : ∀ p ∈ ([2,3,5] : List ℕ), ∀ k : ℕ,
      ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD p^k]) :
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := by
  by_cases zero : n=0
  · exact ⟨0,0,0,by simp [zero]⟩
  obtain ⟨⟨u,v,w⟩,hf,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  have ap (p : ℕ) (hp : p ∈ ([2,3,5] : List ℕ)) : Approx (diag ⟨u,v,w⟩) p n := by
    intro k
    obtain ⟨x,y,z,s⟩ := loc p hp k
    have t := Int.natCast_modEq_iff.mpr s
    push_cast at t
    exact ⟨⟨x,y,z⟩,by simpa only [diag,G.q,zero_mul,add_zero,mul_zero] using t⟩
  have a : Local (diag ⟨u,v,w⟩) n := by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl
    · simpa using ap 2 (by decide)
    · simpa using ap 3 (by decide)
    · simpa using ap 5 (by decide)
  obtain ⟨s,e⟩ := three_places _ hf n (by omega) a
  refine ⟨s.a.natAbs,s.b.natAbs,s.c.natAbs,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [diag,G.q,zero_mul,add_zero,mul_zero,sq_abs] using e.symm

theorem congruences (a b c : ℕ) (h : (a,b,c) ∈ triples) (n : ℕ)
    (loc : ∀ d : ℕ, 0 < d → ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD d]) :
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := by
  apply at_powers a b c h n
  intro p hp k
  have pos : 0 < p := by simp at hp;omega
  exact loc _ (by positivity)

theorem equivalent (a b c : ℕ) (h : (a,b,c) ∈ triples) (n : ℕ) :
    (∀ d : ℕ, 0 < d → ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD d]) ↔
    (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := by
  refine ⟨congruences a b c h n,?_⟩
  rintro ⟨x,y,z,rfl⟩ d _
  exact ⟨x,y,z,Nat.ModEq.refl _⟩

end Pollock.Switch
