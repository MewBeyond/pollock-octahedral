module

public import Pollock.Canonical.Marks

/-! The two local conventions at 2. A depth-zero parity condition
    contributes three directions. A full dyadic group contributes one. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Hurwitz Orbit Orbit.Alignment
variable {A r m : ℕ}

structure Level (m A r : ℕ) : Prop where
  divides : A ∣ 3705
  odd : ∀ v : Place, v.p ∣ m ↔ v.p ∣ A
  size : r = if 2 ∣ m then 3 else 1

theorem unmarked (ha : A ∣ 3705) : Level A A 1 := by
  have n : ¬2 ∣ A := fun h => (by decide : ¬2 ∣ 3705) (h.trans ha)
  exact ⟨ha,fun _ => Iff.rfl,by simp [n]⟩

theorem marked (ha : A ∣ 3705) : Level (2*A) A 3 := by
  refine ⟨ha,fun v => ?_,by simp⟩
  have n : ¬v.p ∣ 2 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq v.prime Nat.prime_two).mp h
    have := v.odd
    omega
  rw [v.prime.dvd_mul,or_iff_right n]

namespace Level
variable (L : Level m A r)

include L in
theorem positive : 0 < r := by rw [L.size];split <;> decide

include L in
theorem small : r ≤ 3 := by rw [L.size];split <;> decide

def tag (i : Fin r) : Fin 3 := ⟨i.val,lt_of_lt_of_le i.isLt L.small⟩

theorem tag_zero : L.tag ⟨0,L.positive⟩ = 0 := rfl

theorem tags (j : Fin 3) : ∃! i : Fin r, 2 ∣ m → j = L.tag i := by
  by_cases h : 2 ∣ m
  · have s := L.size.trans (ite_eq_left h)
    subst r
    exact ⟨j,fun _ => rfl,fun i k => (k h).symm⟩
  have s := L.size.trans (ite_eq_right h)
  subst r
  exact ⟨0,fun t => (h t).elim,fun i _ => Subsingleton.elim _ _⟩

end Level

theorem dyad_lifts (j : Fin 3) :
    ∃ u ∈ localGroup 2, ∃ f, induces u f ∧ Dyadic.action f 0 = j := by
  obtain ⟨f,h⟩ := Dyadic.transitive j
  obtain ⟨a,w,s,hf⟩ := f.property
  let t : Turn 2 := ⟨a,w,s⟩
  exact ⟨t.act,⟨t,rfl⟩,f,fun x => t.apply (hf x),h⟩

def onTwo (j : Fin 3) := (dyad_lifts j).choose

theorem onTwo_mem (j : Fin 3) : onTwo j ∈ localGroup 2 := (dyad_lifts j).choose_spec.1

theorem onTwo_spec {j : Fin 3} {x : Ad} (h : evalAt 2 x = onTwo j) :
    parity x 0 = j := by
  obtain ⟨f,k,e⟩ := (dyad_lifts j).choose_spec.2
  have b := two_spec x
  rw [h] at b
  change Dyadic.action (two x) 0 = _
  rwa [induces_unique b k]

variable (D : Base) (L : Level m A r) (C : Catalogue m)

include L in
theorem conditions (hm : m ∣ 7410) (x : Ad) :
    x ∈ U C ↔ (2 ∣ m → parity x 0 = 0) ∧
      (∀ v : Place, ¬v.p ∣ A → evalAt v.p x ∈ integralGroup v.p) ∧
      ∀ v : Place, v.p ∣ A → evalAt v.p x ∈ localEdge (D v) (axis D v) := by
  simp only [integral_iff D C hm,L.odd]

end Pollock.Canonical
