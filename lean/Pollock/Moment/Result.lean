module

public import Pollock.Moment.Energy
public import Pollock.Explicit.PrimeTest
public import Pollock.Moment.Scale
public import Pollock.StrictKernel

/-! With the tent test and weighted Hecke moments, the unconditional
    kernel computation through ten billion suffices under Hypothesis G. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

def cutoff : ℕ := 56*10^29 - 1

theorem large (F : LFamily) (input : Input F) (g : SquarefreeGRH F)
    (n : ℕ) (hn : cutoff < n) :
    ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i) := by
  obtain ⟨p,hp,hl,lo,hi,ns⟩ := scale (Explicit.Character.Hadamard.tents (Jensen.Chi.hadamard g.dirichlet) g.dirichlet) g n (by unfold cutoff at hn; omega)
  have u : 46296*p^3 + 48*p + 4*p*(10^20) ≤ n := by
    have t := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hl 2)
    linarith only [lo,t,hp.pos]
  obtain ⟨a,m,h,ho,hmin,hmax,hu⟩ := Even.prime_residual hp (by omega) u hi ns
  exact assemble h hu hmax (conditional_form F input g m ho hmin)

theorem overlap : cutoff < kernelLimit := by decide +kernel

theorem positive (F : LFamily) (input : Input F) (g : SquarefreeGRH F)
    (n : ℕ) (hn : 251 ≤ n) :
    ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i) := by
  rcases le_or_gt n kernelLimit with h|h
  · exact kernel_positive n hn h
  · exact large F input g n (overlap.trans h)

theorem exceptions (F : LFamily) (input : Input F) (g : SquarefreeGRH F)
    (n : ℕ) (hn : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := by
  have h : Strict.Range 7 251 n := fun m hm _ => positive F input g m hm
  exact Strict.characterize h n hn le_rfl

theorem seven (F : LFamily) (input : Input F) (g : SquarefreeGRH F)
    (n : ℕ) (_hn : 1 ≤ n) : ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) := by
  have h : Strict.Range 7 251 n := fun m hm _ => positive F input g m hm
  exact Strict.at_most h n le_rfl

end Pollock.Moment
