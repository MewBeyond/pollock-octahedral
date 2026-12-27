module

public import Pollock.Periods

/-! The full dyadic group forces the untwisted Steinberg transfer.
    Its conductor exponent is one, so only even squarefree levels
    dividing 7410 enter the two estimates for even residuals. -/
@[expose] public section
noncomputable section
namespace Pollock

structure SquarefreeGRH (F : LFamily) : Prop where
  dirichlet : ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), CriticalLine χ.LFunction
  standard : ∀ {N : ℕ}, 2 ∣ N → N ∣ 7410 → ∀ f : F.Newform N, CriticalLine (F.std f)
  twists : ∀ {N d : ℕ} [NeZero d], 2 ∣ N → N ∣ 7410 → ∀ (f : F.Newform N)
    (χ : DirichletCharacter ℂ d), χ^2 = 1 → CriticalLine (F.twist f χ)
  symmetricSquares : ∀ {N : ℕ}, 2 ∣ N → N ∣ 7410 → ∀ f : F.Newform N, CriticalLine (F.adj f)

theorem GRH.squarefree {F : LFamily} (g : GRH F) : SquarefreeGRH F where
  dirichlet := g.dirichlet
  standard _ h := g.standard (dvd_trans h (by decide : 7410 ∣ 14820))
  twists _ h := g.twists (dvd_trans h (by decide : 7410 ∣ 14820))
  symmetricSquares _ h := g.symmetricSquares (dvd_trans h (by decide : 7410 ∣ 14820))

end Pollock
