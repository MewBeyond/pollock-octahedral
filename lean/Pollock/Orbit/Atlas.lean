module

public import Pollock.Orbit.Slot

/-! A list of double coset representatives. Only values on this
    finite list occur in the degree-p eigenfunction equations. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Action Split
variable {m s d : ℕ}

structure Chart (v : Valid m s) (d : ℕ) where
  subgroups : Catalogue m
  rep : Fin (d+1) → Action
  origin : rep 0 = 1
  valid : ∀ i, Restricted (rep i)
  classes : ∀ x, Restricted x → ∃! i, (subgroups.compact v.level).same x (rep i)

namespace Chart
variable {v : Valid m s} (X : Chart v d)

def C : Compact m := X.subgroups.compact v.level

open scoped Classical in
def label (x : Action) := if h : Restricted x then (X.classes x h).choose else (0:Fin (d+1))

theorem realizes {x : Action} (h : Restricted x) : X.C.same x (X.rep (X.label x)) := by
  rw [label,dite_eq_left h]
  exact (X.classes x h).choose_spec.1

theorem only {x : Action} (h : Restricted x) {i : Fin (d+1)} (e : X.C.same x (X.rep i)) :
    X.label x = i := (X.classes x h).unique (X.realizes h) e

theorem identifies (i : Fin (d+1)) : X.label (X.rep i) = i :=
  X.only (X.valid i) (Compact.same.refl _ _)

theorem congruent {x y : Action} (hx : Restricted x) (hy : Restricted y) (w : X.C.same x y) :
    X.label x = X.label y := X.only hx (w.trans (X.realizes hy))

variable {p : ℕ} [Fact p.Prime] (D : Data ℤ_[p]) (f : Fin (d+1) → ℂ) (z : ℂ)

def Equation : Prop :=
  ∀ x : Fin (d+1), ∑ i : Index p, f (X.label (X.rep x * hop D i)) = z*f x

theorem extend (ho : p%2=1) (hn : ¬p ∣ m) (h : X.Equation D f z)
    {x : Action} (hx : Restricted x) :
    ∑ i : Index p, f (X.label (x*hop D i)) = z*f (X.label x) := by
  obtain ⟨σ,e⟩ := shuffle D X.subgroups v.level ho hn (X.realizes hx)
  rw [← h (X.label x),← Equiv.sum_comp σ (fun i => f (X.label (X.rep (X.label x)*hop D i)))]
  exact Finset.sum_congr rfl fun i _ => congrArg f (X.congruent
    (hx.mul (restricted_hop _ _)) ((X.valid _).mul (restricted_hop _ _)) (e i))

end Chart

end Pollock.Orbit
