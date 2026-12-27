module

public import Pollock.Canonical.Incidence
public import Pollock.Weights.Based

/-! Push the uniform law on local directions to the double coset set. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Stabilizer

variable {m s d A r : ℕ} {v : Valid m s} {X : Chart v d}

namespace Panels
variable (F : Panels X A r)

def mass (i : Fin (d+1)) : ℝ :=
  Nat.card {u : Directions A r // F.diagram.target u = i} / (Nat.card (Directions A r):ℝ)

theorem probability (hr : 0 < r) (i : Fin (d+1)) :
    F.mass i * Nat.card (Directions A r) =
      Nat.card {u : Directions A r // F.diagram.target u = i} :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (directions_pos _ hr).ne')

def transport (hr : 0 < r) : Transport A r d (count (X := X)) F.mass :=
  ⟨F.diagram,F.probability hr⟩

theorem at_key (hr : 0 < r) (u : Directions A r) :
    Edges.Object (F.transport hr) u = point (U X.subgroups) (F.direct.atKey u) := by
  change forget X (F.directions u).val = _
  rw [direction_base]
  rfl

theorem rotational (hr : 0 < r) (u : Directions A r) (g : Hurwitz.G) :
    g • Edges.Object (F.transport hr) u = Edges.Object (F.transport hr) u ↔
      (F.direct.atKey u)⁻¹ * (embed g * F.direct.atKey u) ∈ U X.subgroups := by
  rw [F.at_key]
  exact equals (x := embed g * F.direct.atKey u) (y := F.direct.atKey u)

theorem normalize (hr : 0 < r) : ∑ i, F.mass i = 1 := (F.transport hr).total hr

theorem target (hr : 0 < r) (u : Directions A r) (h : F.direct.atKey u ∈ U X.subgroups) :
    (F.transport hr).target u = 0 := by
  have e : Edges.Object (F.transport hr) u = point (U X.subgroups) 1 :=
    (F.at_key hr u).trans (equals.mpr (by rw [inv_one,one_mul];exact h))
  change index X (Edges.Object (F.transport hr) u) = 0
  rw [e,index_zero]

end Panels

end Pollock.Canonical
