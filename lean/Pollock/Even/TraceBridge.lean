module

public import Pollock.Even.Fixed

/-! Double-count the oriented tuples with a stabilizer element.
    The equivalence used here is constructed in Edges.Loops from
    the action on the column lattices. -/
@[expose] public section
noncomputable section
namespace Pollock.Even.Based

open Stabilizer

variable {A d : ℕ} {s : Fin (d+1) → ℕ} {μ : Fin (d+1) → ℝ}
    (T : Transport A 1 d s μ)

abbrev Loops := Σ u : Directions A 1, Fin (s (T.target u))

def Labeling : Prop := Nonempty ((Fin 2 × Loops T) ≃ Markers A)

theorem loop_count : Nat.card (Loops T) = (d+1) * (24 * 2 ^ places A) := by
  classical
  rw [Loops,Nat.card_sigma]
  simp only [Nat.card_fin]
  let h := Equiv.sigmaFiberEquiv T.target
  rw [← h.sum_comp (fun u => s (T.target u)),Fintype.sum_sigma]
  refine (Finset.sum_congr rfl (fun x _ => ?_)).trans T.trace_eq
  have e (l : {t // T.target t = x}) : T.target (h ⟨x,l⟩) = x := l.property
  simp only [e,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem twice (h : Labeling T) : 2*((d+1)*(24*2^places A)) = number A := by
  obtain ⟨e⟩ := h
  have w := Nat.card_congr e
  rwa [Nat.card_prod,Nat.card_fin,loop_count,marker_card] at w

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem counts : number 247 = 1152 ∧ number 741 = 4224 ∧
    number 1235 = 4992 ∧ number 3705 = 18432 := by decide +kernel

theorem dimension (h : Labeling T) (ha : A ∣ 3705) (big : 247 ∣ A) :
    d+1 = classes A := by
  have x := twice T h
  have a : A = 247 ∨ A = 741 ∨ A = 1235 ∨ A = 3705 := by
    rw [← listed] at ha
    simp [factors] at ha
    omega
  obtain ⟨c₁,c₂,c₃,c₄⟩ := counts
  obtain ⟨d₁,d₂,d₃,d₄⟩ := trace_values
  rcases a with rfl|rfl|rfl|rfl <;>
    norm_num [places,flag,c₁,c₂,c₃,c₄,d₁,d₂,d₃,d₄] at x ⊢ <;> omega

end Pollock.Even.Based
