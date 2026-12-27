module

public import Pollock.Orbit.Average
public import Pollock.Torus.Factors
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Local test vectors in the completed period formula. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.CST
open Orbit Orbit.Alignment Pollock.Lattice MeasureTheory Finset

variable {p m A D q N : ℕ} [Fact p.Prime]

structure Test (C : Catalogue m) (D : ℕ) (y : V ℤ_[p]) where
  R : Haar.Ramified p D
  W : Type
  [add : NormedAddCommGroup W]
  [space : InnerProductSpace ℂ W]
  vector : W
  ne : vector ≠ 0
  action : Equiv.Perm (V ℚ_[p]) → W → W
  fixed : ∀ u ∈ C.U p, action u vector = vector
  repr : R.Ω → Turn p
  coord : R.Ω → ℤ_[p]
  pure : ∀ x, (repr x).w = scale (coord x) y
  primitive : ∀ x, IsUnit (repr x).a ∨ IsUnit (coord x)

attribute [instance] Test.add Test.space

namespace Test
variable {C : Catalogue m} {y : V ℤ_[p]} (T : Test C D y)

def coefficient (x : T.R.Ω) :=
  inner ℂ (T.action (T.repr x).act T.vector) T.vector / inner ℂ T.vector T.vector

def integral := ‖∫ x, T.coefficient x ∂T.R.ν‖

theorem value (hm : m ∣ N) (hN : Squarefree N) (hp : p = 2 ∨ p ∣ m)
    (hy : Local m y) (hn : sqn y = N) (x : T.R.Ω) : T.coefficient x = 1 := by
  have hu := Centralizer.member C hm hN hp _ _ _ hy (T.pure x) (T.primitive x) hn
  rw [coefficient,T.fixed _ hu,div_self (inner_self_ne_zero.mpr T.ne)]

theorem evaluate (hm : m ∣ N) (hN : Squarefree N) (hp : p = 2 ∨ p ∣ m)
    (hy : Local m y) (hn : sqn y = N) : T.integral = 2 * part D p := by
  have h : T.coefficient = fun _ => 1 := funext (T.value hm hN hp hy hn)
  rw [integral,h,MeasureTheory.integral_const,norm_smul,norm_one,mul_one,
    Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,T.R.volume]

end Test

end Pollock.Torus.CST
