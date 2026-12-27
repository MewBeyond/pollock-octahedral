module

public import Pollock.Torus.Model

/-! The local transfer is supplied on the two representation classes.
    The class, its fixed line, the restrictions on the global level, and
    the contribution of the wild twist are then determined in Lean. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus
open Lines Inertia

/-- Eigenvectors for the inertia-invariant part of the ramified twist.
    A single wild element acts by minus one on the ambient space. -/
structure Wild (c : ℕ → ℕ → ℝ) where
  n : ℕ
  w : Fin n → Inertia.V
  eigen : Fin n → ℂ
  nonzero : ∀ j, w j ≠ 0
  invariant : ∀ j, (-1:ℂ) • w j = w j
  powers : ∀ k, 0 < k → 2*(c 2 k : ℂ) = ∑ j, (eigen j)^k

variable {A q : ℕ} {c u : ℕ → ℕ → ℝ}

theorem Wild.vanish (w : Wild u) (k : ℕ) (hk : 0 < k) : u 2 k = 0 := by
  have t := w.powers k hk
  have z : IsEmpty (Fin w.n) :=
    ⟨fun j => w.nonzero j (wild_twist (w.invariant j))⟩
  simpa using t

/-- Odd part of the newform level, an irreducible representation on the
    division algebra with a marked-line fixed vector and the two cases of
    local Jacquet–Langlands. The coefficient convention uses half-traces. -/
structure Place (A q : ℕ) (c : ℕ → ℕ → ℝ) where
  oddLevel : ℕ
  pos : 0 < oddLevel
  level : oddLevel ∣ A
  τ : DyadicType
  r : ℝ
  s : ℝ
  powers : ∀ k, 0 < k → 2*c 2 k = r^k
  full : Bool
  localRep : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (R : Dyadic.Representation W),
    (full = true → ∀ g, R.ρ g R.v = R.v) ∧
    (R.lines.Trivial → τ = .steinberg ∧ q = 2*oddLevel ∧ Transfer .steinberg r s) ∧
    (R.lines.Standard → τ = .tame ∧ q = 4*oddLevel ∧ Transfer .tame r s)

namespace Place
variable (P : Place A q c)

theorem classify : (P.τ = .steinberg ∧ q = 2*P.oddLevel ∧ Transfer .steinberg P.r P.s) ∨
    (P.τ = .tame ∧ q = 4*P.oddLevel ∧ Transfer .tame P.r P.s) := by
  obtain ⟨W,a,m,R,_,st,sc⟩ := P.localRep
  exact R.lines.either.imp st sc

theorem transfer : Transfer P.τ P.r P.s := by
  rcases P.classify with ⟨h,_,e⟩|⟨h,_,e⟩ <;> rw [h] <;> exact e

theorem unmarked (h : P.full = true) :
    P.τ = .steinberg ∧ q = 2*P.oddLevel ∧ Transfer .steinberg P.r P.s := by
  obtain ⟨W,a,m,R,fix,st,_⟩ := P.localRep
  exact st (R.lines.all_fixed (fix h))

include P in
theorem positive : 0 < q := by
  have h := P.pos
  rcases P.classify with ⟨_,e,_⟩|⟨_,e,_⟩ <;> rw [e] <;> positivity

include P in
theorem even : 2 ∣ q := by
  rcases P.classify with ⟨_,e,_⟩|⟨_,e,_⟩ <;> rw [e]
  · exact dvd_mul_right _ _
  exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _

include P in
theorem divides : q ∣ 4*A := by
  rcases P.classify with ⟨_,e,_⟩|⟨_,e,_⟩ <;> rw [e]
  · exact mul_dvd_mul (by decide) P.level
  exact mul_dvd_mul (dvd_refl _) P.level

theorem squarefree_level (h : P.full = true) : q ∣ 2*A := by
  rw [(P.unmarked h).2.1]
  exact mul_dvd_mul (dvd_refl _) P.level

def Matches (τ : DyadicType) (adj : ℕ → ℝ) :=
  P.τ = τ ∧ ∀ k, 0 < k → adj (2^k) = P.s^k

theorem trace {τ : DyadicType} {adj : ℕ → ℝ} (e : P.Matches τ adj) :
    DyadicTrace τ c adj := by
  obtain ⟨rfl,pow⟩ := e
  exact ⟨P.r,P.s,P.transfer,fun k hk => ⟨P.powers k hk,pow k hk⟩⟩

include P in
theorem std_bound (k : ℕ) (hk : 0 < k) : c 2 k ≤ 1/(2*Real.sqrt (2^k:ℕ)) := by
  let f := fun n : ℕ => P.s^(n.factorization 2)
  have e : P.Matches P.τ f := by
    refine ⟨rfl, fun j _ => ?_⟩
    simp [f, Nat.Prime.factorization_pow Nat.prime_two]
  exact (P.trace e).bound k hk

end Place
end Pollock.Torus
