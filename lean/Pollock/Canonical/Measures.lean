module

public import Pollock.Canonical.Classes
public import Pollock.Even.Volume

/-! Class probability spaces constructed from the chart used for the
    torus points, with only the orthonormal frame supplied separately. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz
variable {A d s : ℕ} {f : Fin d → ℝ}

section
variable {v : Valid A s} (ha : A ∣ 3705) (X : Orbit.Chart v d)

def plainMass := (panels standard (unmarked ha) X).mass

def volume (F : Frame (plainMass ha X) f) : Even.Volume A d f where
  μ := plainMass ha X
  stab := Panels.count (X := X)
  transport := (panels standard (unmarked ha) X).transport (by decide)
  edges := plainScene standard ha X
  frame := F

theorem plain_exists (ha : A ∣ 3705) (v : Valid A s) :
    ∃ d : ℕ, Nonempty (Orbit.Chart v d) := charts_exist (unmarked ha) v

end

section
variable {v : Valid (2*A) s} (ha : A ∣ 3705) (X : Orbit.Chart v d)

def markedMass := (panels standard (marked ha) X).mass

def measure (F : Frame (markedMass ha X) f) : Mass A d f where
  μ := markedMass ha X
  stab := Panels.count (X := X)
  transport := (panels standard (marked ha) X).transport (by decide)
  edges := markedScene standard ha X
  frame := F

theorem marked_exists (ha : A ∣ 3705) (v : Valid (2*A) s) :
    ∃ d : ℕ, Nonempty (Orbit.Chart v d) := charts_exist (marked ha) v

end

end Pollock.Canonical
