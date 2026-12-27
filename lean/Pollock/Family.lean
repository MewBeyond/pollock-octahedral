module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! Unit-normalized L-functions. The critical-line condition is a
    statement about zeros in the open strip. -/
@[expose] public section
noncomputable section
namespace Pollock

structure LFamily where
  Newform : ℕ → Type
  std : {N : ℕ} → Newform N → ℂ → ℂ
  twist : {N d : ℕ} → Newform N → DirichletCharacter ℂ d → ℂ → ℂ
  adj : {N : ℕ} → Newform N → ℂ → ℂ

def CriticalLine (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → f z = 0 → z.re = 1/2

structure GRH (F : LFamily) : Prop where
  dirichlet : ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), CriticalLine χ.LFunction
  standard : ∀ {N : ℕ}, N ∣ 14820 → ∀ f : F.Newform N, CriticalLine (F.std f)
  twists : ∀ {N d : ℕ} [NeZero d], N ∣ 14820 → ∀ (f : F.Newform N)
    (χ : DirichletCharacter ℂ d), χ^2 = 1 → CriticalLine (F.twist f χ)
  symmetricSquares : ∀ {N : ℕ}, N ∣ 14820 → ∀ f : F.Newform N, CriticalLine (F.adj f)

end Pollock
