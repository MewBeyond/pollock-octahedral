module

public import Pollock.Canonical.Mean
public import Pollock.Orbit.Expansion
public import Pollock.Seed

/-! The period and initial distribution are computed from the
    orthonormal eigenvectors. Only prime Hecke equations away from
    the level are needed to construct the translated average. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Canonical MeasureTheory
variable {m N s d : ℕ} {v : Valid m s} {μ : Fin (d+1) → ℝ} {f : Fin d → ℝ}
    (S : Setup m N) (X : Chart v d) (F : Frame μ f)

def period (i : Fin d) : ℝ :=
  mean S X.subgroups (fun z => F.U (label S X z) i.succ)

theorem integral_period [MeasurableSpace (Domain N)] (ν : Measure (Domain N))
    [IsProbabilityMeasure ν] (h : Law S X.subgroups ν) (i : Fin d) :
    (∫ ω, F.U (label S X (projection S X.subgroups ω)) i.succ ∂ν) = period S X F i :=
  haar_mean h (fun z => F.U (label S X z) i.succ)

def Equations (Z : Fin d → ℕ → ℝ) : Prop :=
  ∀ (i : Fin d) (p : ℕ) [Fact p.Prime], p%2=1 → ¬p ∣ m →
    ∀ D : Split.Data ℤ_[p], X.Equation D (fun k => (F.U k i.succ:ℂ))
      ((Real.sqrt p * Z i p:ℝ):ℂ)

def expansion {Z : Fin d → ℕ → ℝ} (h : Equations X F Z) :
    Expansion X F (period S X F) N Z where
  count := count S X.subgroups
  chart := placement S X.subgroups
  weight _ := weight S X.subgroups
  pos _ := weight_pos _ _
  total := total S X.subgroups
  period i := by
    unfold period mean
    exact Finset.sum_congr rfl fun j _ => by rw [label_value]
  degree := h

theorem odd {n : ℕ} (q : Shape n) : Setup (2*q.A) (2*q.A*q.t) :=
  ⟨(Orbit.marked q).level,dvd_mul_right _ _,by have := q.ap;have := q.tp;positivity,odd_seed q⟩

theorem even {b n : ℕ} (q : Shape n) [NeZero b]
    (h : (b = 1 ∧ q.A*q.t%4 = 1) ∨ (b = 2 ∧ q.A*q.t%2 = 1)) :
    Setup q.A (b*q.A*q.t) :=
  ⟨(Orbit.unmarked q).level,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    by have := q.ap;have := q.tp;have := NeZero.pos b;positivity,even_seed h⟩

end Pollock.Toric
