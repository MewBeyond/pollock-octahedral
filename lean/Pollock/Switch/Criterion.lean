module

public import Pollock.Switch.Natural

/-! A one-modulus criterion for the 95 Jones–Pall triples. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram Companion

/-- At a supported prime a single congruence suffices. Its modulus contains
    the target valuation plus three binary digits, or one odd digit. -/
theorem single_place {g : Triple} {n m p x y z : ℕ} [Fact p.Prime]
    (hm : p^eps p ∣ m) (hn : 0 < n) (e : g.F x y z ≡ n [MOD m*n]) :
    Approx (diag g) p n := by
  obtain ⟨i,a,ha,hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p
    (Fact.out : Nat.Prime p).ne_one
  have div : p^(i+eps p) ∣ m*n := by
    rw [hi,pow_add,mul_comm m]
    exact mul_dvd_mul (dvd_mul_right _ _) hm
  have step : p^i*a ≡ g.F x y z [MOD p^(i+eps p)] := by
    rw [← hi]
    exact e.symm.of_dvd div
  obtain ⟨t,ht⟩ := lift_power ha step
  apply approximate
  refine ⟨t*x,t*y,t*z,?_⟩
  rw [hi,Nat.cast_one,one_mul]
  unfold Triple.F at *
  push_cast at ht ⊢
  linear_combination ht

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- A single modulus works uniformly for the 95 triples, including n = 0. -/
theorem single (a b c : ℕ) (h : (a,b,c) ∈ triples) (n : ℕ) :
    (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD 120*n]) ↔
    (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := by
  constructor
  · rintro ⟨x,y,z,eq⟩
    by_cases zero : n=0
    · exact ⟨0,0,0,by simp [zero]⟩
    obtain ⟨⟨u,v,w⟩,hf,e⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    let g : Triple := ⟨u,v,w⟩
    have en : g.F x y z ≡ n [MOD 120*n] := eq
    have pos : 0 < n := by omega
    have loc : Local (diag g) n := by
      intro p hp
      simp at hp
      rcases hp with rfl|rfl|rfl
      · simpa using single_place (p:=2) (by decide) pos en
      · simpa using single_place (p:=3) (by decide) pos en
      · simpa using single_place (p:=5) (by decide) pos en
    obtain ⟨s,es⟩ := three_places g hf n (by omega) loc
    refine ⟨s.a.natAbs,s.b.natAbs,s.c.natAbs,?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [g,diag,G.q,zero_mul,add_zero,mul_zero,sq_abs] using es.symm
  rintro ⟨x,y,z,rfl⟩
  exact ⟨x,y,z,Nat.ModEq.refl _⟩

end Pollock.Switch
