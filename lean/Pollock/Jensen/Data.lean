module

public import Pollock.Jensen.DerivativeChi
public import Pollock.Jensen.Order
public import Pollock.Jensen.Automorphic

/-! The two interfaces used by the period packets. The character side needs only GRH. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

open Explicit Character

theorem hadamard
    (g : ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), CriticalLine χ.LFunction) :
    Character.Hadamard := by
  intro d hd χ hp hr δ hδ hc
  exact produce hp hδ hc hr (slow hp hr) (g χ)

def oddSpectrum (hp : χ.IsPrimitive) (hr : χ.IsQuadratic) (ho : χ.Odd)
    (g : CriticalLine χ.LFunction) : Spectrum .character (L q/2) χ.LFunction := by
  have hq : q ≠ 1 := by
    intro e
    subst q
    have t : (-1:ZMod 1) = 1 := Subsingleton.elim _ _
    have u : χ (-1) = -1 := ho
    rw [t,map_one] at u
    norm_num at u
  exact (produce hp (by decide : 1 ≤ 1) (by rw [pow_one];exact ho)
    hr (slow hp hr) g).some.odd hq

end Chi

/-- The Euler series is used only in the domain of absolute convergence. -/
structure LData {s : Side} (A : Arch s) (C : ℝ) (F : ℂ → ℂ) (c : ℕ → ℕ → ℝ) where
  completed : Completed A C F
  derivative : Explicit.Euler F c

def LData.source {s : Side} {A : Arch s} {C : ℝ} {F : ℂ → ℂ} {c : ℕ → ℕ → ℝ}
    (h : LData A C F c) (g : CriticalLine F) : Explicit.Source A C F c :=
  ⟨(h.completed.spectrum g).some,h.completed.regular,h.derivative⟩


end Pollock.Jensen
