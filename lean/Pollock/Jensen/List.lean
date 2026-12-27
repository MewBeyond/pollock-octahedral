module

public import Pollock.Jensen.Derivative

/-! Enumerate all imaginary zeros with multiplicity. Growth over a shift of two rules out a finite list. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson.Side

abbrev Slots (F : ℂ → ℂ) := Σ y : ℂ, Fin (mult F y)

def Rise (F : ℂ → ℂ) : Prop :=
  Tendsto (fun b => height F (b+2) - height F b) atTop atTop

variable {F : ℂ → ℂ} {u : ℝ}

theorem slots {f : ℂ → ℝ} (hf : ∀ y, 0 ≤ f y) (h : HasSum (fun y => (mult F y:ℝ)*f y) u) :
    HasSum (fun a : Slots F => f a.1) u := by
  have e : (fun y => ∑' _ : Fin (mult F y), f y) = fun y => (mult F y:ℝ)*f y := by
    ext y
    simp
  have t : Summable (fun a : Slots F => f a.1) := by
    refine (summable_sigma_of_nonneg (fun a => hf a.1)).mpr ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _),?_⟩
    rw [e]
    exact h.summable
  have hv := t.tsum_sigma
  rw [e,h.tsum_eq] at hv
  exact hv ▸ t.hasSum

theorem inc_upper (hu : 1 ≤ u) (v : ℝ) : increment (u+2) u v ≤ log 3 := by
  have hr : 0 < u := by linarith
  unfold increment
  rw [← log_div (by positivity) (by positivity),div_le_iff₀ (by norm_num),mul_comm,
    ← show log (3^2) = 2*log 3 by rw [log_pow];norm_num]
  exact log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr (by
    nlinarith [sq_nonneg v]))

namespace Aligned
variable (h : Aligned F)
include h

theorem expand (hu : 0 < u) :
    HasSum (fun a : Slots F => base u a.1.im) (deriv (height F) u) :=
  slots (f := fun y => base u y.im) (by intro; unfold base;positivity) (h.fractions hu)

theorem countable : Countable (Slots F) := by
  have hc := (h.expand (show 0 < 1 by norm_num)).summable.countable_support
  refine countable_univ_iff.mp (hc.mono ?_)
  intro a _
  rw [Function.mem_support,base]
  positivity

theorem infinite (g : Rise F) : Infinite (Slots F) := by
  by_contra! hfinite
  let : Fintype (Slots F) := Fintype.ofFinite _
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (g.eventually (eventually_gt_atTop (Fintype.card (Slots F)*log 3)))).exists
  have ht : 0 < u := by linarith
  have ht' := (slots (F := F) (f := fun y => increment (u+2) u y.im)
    (fun _ => inc_nonneg ht (by linarith) _)
    (h.sum_inc (by linarith) ht)).tsum_eq
  apply (not_le.mpr he)
  rw [← ht',tsum_fintype]
  exact (Finset.sum_le_sum fun a _ => inc_upper hu a.1.im).trans (by simp)

theorem enumerate (g : Rise F) : ∃ z : ℕ → ℂ,
    (∀ j, F (z j) = 0) ∧
    ∀ b, 0 < b → HasSum (fun n => base b (z n).im) (deriv (height F) b) := by
  let := h.countable
  let := h.infinite g
  let := (nonempty_denumerable (Slots F)).some
  let e := (Denumerable.eqv (Slots F)).symm
  refine ⟨fun n => (e n).1,fun n => h.at_zero (Nat.ne_of_gt ?_),fun b hb =>
    e.hasSum_iff.mpr (h.expand hb)⟩
  exact Nat.zero_lt_of_lt (e n).2.isLt

end Aligned

end Pollock.Jensen
