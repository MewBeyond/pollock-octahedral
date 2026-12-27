module

public import Pollock.Orbit.Atlas
public import Pollock.Orbit.Matrices

/-! Insert a tuple of integral matrices into exactly the specified places.
    We evaluate singular tuples separately. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Alignment Action Split
variable {s m : ℕ}

local instance pr (p : ↥s.primeFactors) : Fact p.val.Prime :=
  ⟨(Nat.mem_primeFactors.mp p.property).1⟩

namespace Bundle

def Live (Y : Matrices s) := ∀ p, (Y p).det ≠ 0

theorem one_live (s : ℕ) : Live (1 : Matrices s) := by
  intro p
  change (1 : M ℤ_[p.val]).det ≠ 0
  simp

theorem as_live (i : Translations s) : Live (asMatrices i) := by
  intro p
  rw [asMatrices,insertMatrix,Index.determinant]
  exact Nat.cast_ne_zero.mpr (i p).positive.ne'

theorem dvd (p : ↥s.primeFactors) : p.val ∣ s := (Nat.mem_primeFactors.mp p.property).2.1

theorem away (v : Valid m s) (p : ↥s.primeFactors) : ¬p.val ∣ m := by
  intro h
  exact (Fact.out : p.val.Prime).not_dvd_one
    (v.cp.gcd_eq_one ▸ Nat.dvd_gcd (dvd p) h)

theorem odd (v : Valid m s) (p : ↥s.primeFactors) : p.val%2 = 1 :=
  Translations.odd_prime v.odd (dvd p)

def data (v : Valid m s) (p : ↥s.primeFactors) : Data ℤ_[p.val] :=
  Translations.split v.odd (dvd p)

open scoped Classical in
def component (v : Valid m s) (p : ↥s.primeFactors) (A : LocalMatrix p) :
    Equiv.Perm (V ℚ_[p.val]) :=
  if h : A.det ≠ 0 then (data v p).send A h else 1

theorem live_eq (v : Valid m s) (p : ↥s.primeFactors) {A : LocalMatrix p}
    (h : A.det ≠ 0) : component v p A = (data v p).send A h := by
  rw [component,dite_eq_left h]

def assemble (v : Valid m s) (Y : Matrices s) : Action :=
  ⟨fun p => if h : p ∈ s.primeFactors then component v ⟨p,h⟩ (Y ⟨p,h⟩) else 1⟩

variable (v : Valid m s) (Y : Matrices s)

theorem places (p : ↥s.primeFactors) : (assemble v Y).run p.val = component v p (Y p) := by
  simp only [assemble,dite_eq_left p.property]

theorem rest {q : ℕ} [Fact q.Prime] (h : q ∉ s.primeFactors) :
    (assemble v Y).run q = 1 := by simp only [assemble,dite_eq_right h]

theorem restricted : Restricted (assemble v Y) := by
  constructor
  · intro l _
    by_cases h : l ∈ s.primeFactors
    · rw [places v Y ⟨l,h⟩]
      unfold component
      split
      · exact ⟨_,rfl⟩
      exact ⟨_,Turn.identity_act.symm⟩
    exact ⟨_,(rest v Y h).trans Turn.identity_act.symm⟩
  exact ⟨s,fun l _ h => rest v Y (fun e => h.not_ge (Nat.le_of_dvd v.pos (dvd ⟨l,e⟩)))⟩

theorem empty : assemble v 1 = 1 := by
  apply Action.ext
  intro p _
  by_cases h : p ∈ s.primeFactors
  · let q : ↥s.primeFactors := ⟨p,h⟩
    rw [places v 1 q,live_eq _ _ (one_live _ q)]
    exact (data v q).neutral _
  exact rest _ _ h

theorem translations (i : Translations s) : assemble v (asMatrices i) = move v i := by
  apply Action.ext
  intro p _
  by_cases h : p ∣ s
  · let q : ↥s.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨Fact.out,h,v.pos.ne'⟩⟩
    rw [places v _ q,live_eq _ _ (as_live i q)]
    simp only [move,Translations.step,dite_eq_left h]
    rfl
  rw [rest _ _ (fun e => h (dvd ⟨p,e⟩))]
  simp [move,Translations.step,h]

end Bundle

end Pollock.Orbit
