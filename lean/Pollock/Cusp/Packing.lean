module

public import Pollock.GaussSum
public import Mathlib.Data.ZMod.Basic

/-! Packing a ternary shell by reduction modulo floor(2√k)+1.
    This works without a choice of Euclidean coordinates or of Haar measure. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

abbrev Triple (R : Type) := Fin 3 → R

structure Integral where
  a : ℤ
  b : ℤ
  c : ℤ
  ab : ℤ
  bc : ℤ
  ca : ℤ

def Integral.eval (q : Integral) {R : Type} [CommRing R] (x : Triple R) : R :=
  q.a*x 0^2 + q.b*x 1^2 + q.c*x 2^2 +
  q.ab*x 0*x 1 + q.bc*x 1*x 2 + q.ca*x 2*x 0

def Integral.Positive (q : Integral) : Prop := ∀ x : Triple ℤ, x ≠ 0 → 0 < q.eval x

def mainForm : Integral := ⟨15,19,26,0,0,0⟩

theorem main_positive : mainForm.Positive := by
  intro x hx
  contrapose! hx
  simp [Integral.eval,mainForm] at hx
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

namespace Integral

theorem diff (q : Integral) (x y : Triple ℤ) :
    q.eval (x-y) + q.eval (x+y) = 2*(q.eval x + q.eval y) := by
  simp only [eval,Pi.sub_apply,Pi.add_apply]
  ring

theorem square (q : Integral) (x : Triple ℤ) (a : ℤ) :
    q.eval (fun i => a*x i) = a^2*q.eval x := by
  simp only [eval]
  ring

theorem nonneg {q : Integral} (h : q.Positive) (x : Triple ℤ) : 0 ≤ q.eval x := by
  by_cases hx : x = 0
  · simp [hx,eval]
  exact (h _ hx).le

def Shell (q : Integral) (k : ℕ) := {x : Triple ℤ // x ≠ 0 ∧ q.eval x = k}

variable {q : Integral} {k : ℕ}

def modulus (k : ℕ) := (4*k).sqrt+1
instance mod_pos (k : ℕ) : NeZero (modulus k) := ⟨Nat.succ_ne_zero _⟩

def reduce (x : q.Shell k) : Triple (ZMod (modulus k)) := fun i => x.val i

theorem separate (h : q.Positive) : Function.Injective (reduce (q := q) (k := k)) := by
  intro x y eq
  have dv (i) : (modulus k:ℤ) ∣ y.val i - x.val i :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun eq i))
  choose z hz using dv
  have ev : y.val - x.val = fun i => (modulus k:ℤ)*z i := funext hz
  by_cases a : z = 0
  · simp [a] at ev
    exact Subtype.ext (sub_eq_zero.mp ev).symm
  have pos := h z a
  have big : (4:ℤ)*k < (modulus k:ℤ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (4*k)
  have e := diff q y.val x.val
  rw [ev,square,x.property.2,y.property.2] at e
  exfalso
  nlinarith [nonneg h (y.val+x.val),show 1 ≤ q.eval z by omega]

theorem shell_finite (h : q.Positive) (k : ℕ) : Finite (q.Shell k) :=
  Finite.of_injective reduce (separate h)

theorem pack (h : q.Positive) (k : ℕ) :
    (Nat.card (q.Shell k):ℝ) ≤ (1+2*Real.sqrt (k:ℝ))^3 := by
  have a := Nat.card_le_card_of_injective _ (separate (k := k) h)
  rw [Nat.card_fun,show Nat.card (ZMod (modulus k)) = modulus k by
      rw [Nat.card_eq_fintype_card,ZMod.card],Nat.card_fin] at a
  have b : ((4*k).sqrt:ℝ)^2 ≤ 4*(k:ℝ) := by exact_mod_cast Nat.sqrt_le' (4*k)
  have e : (modulus k:ℝ) ≤ 1+2*Real.sqrt (k:ℝ) := by
    unfold modulus
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k),Real.sqrt_nonneg (k:ℝ)]
  exact le_trans (by exact_mod_cast a : (Nat.card (q.Shell k):ℝ) ≤ (modulus k:ℝ)^3)
    (pow_le_pow_left₀ (by positivity) e _)

def shells (q : Integral) (h : q.Positive) : Shells where
  r k := Nat.card (q.Shell k)
  origin := by
    let _ : IsEmpty (q.Shell 0) := ⟨fun x => by
      have := h x.val x.property.1
      rw [x.property.2] at this
      exact (lt_irrefl (0:ℤ)) this⟩
    simp
  packing k _ := pack h k

theorem gaussian (h : q.Positive) : primal (q.shells h) < 51/50 := primal_bound _

end Integral
end Pollock.Waibel
