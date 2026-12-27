module

public import Pollock.Orbit.Coefficients
public import Pollock.Canonical.Measures

/-! One finite spectral model for both the conductor translates and the
    auxiliary walks. A single list of class representatives and a single
    set of unramified Euler traces control both calculations. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice

variable {d m s N : ℕ} {μ : Fin (d+1) → ℝ} {f : Fin d → ℝ} {v : Valid m s}

structure Expansion (X : Chart v d) (F : Frame μ f) (P : Fin d → ℝ) (N : ℕ)
    (Z : Fin d → ℕ → ℝ) where
  count : ℕ
  chart : Placement (initial N) count
  weight : Fin count → ℝ
  pos : ∀ a, 0 < weight a
  total : ∑ a, weight a = 1
  period : ∀ i : Fin d, ∑ a, weight a *
    F.U (X.label (chart.torus a*Alignment.align (initial N) m)) i.succ = P i
  degree : ∀ (i : Fin d) (p : ℕ) [Fact p.Prime], p%2=1 → ¬p ∣ m →
    ∀ D : Split.Data ℤ_[p], X.Equation D (fun k => (F.U k i.succ:ℂ))
      ((Real.sqrt p * Z i p:ℝ):ℂ)

variable {X : Chart v d} {F : Frame μ f} {P h : Fin d → ℝ} {Z : Fin d → ℕ → ℝ}
    (A : Expansion X F P N Z)

attribute [local instance] pr

def Expansion.restrict (T : ∀ i, HeckeAction s (h i))
    (same : ∀ i p, p ∈ s.primeFactors → (T i).alpha p + ((T i).alpha p)⁻¹ = (Z i p:ℂ)) :
    Average F P h N v T where
  X := X
  count := A.count
  chart := A.chart
  weight := A.weight
  pos := A.pos
  total := A.total
  period := A.period
  degree i p := by
    rw [firstEigen,same i p.val p.property,← Complex.ofReal_mul]
    exact A.degree i p.val (Bundle.odd v p) (Bundle.away v p) _

theorem divisor {n : ℕ} (q : Shape n) : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩

end Pollock.Orbit
