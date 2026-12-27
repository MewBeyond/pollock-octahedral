module

public import Pollock.Stabilizer.Finite
public import Pollock.Hurwitz.Incidence

/-! Counting identifications with the base vertex. For each global
    class an orientation and one of the base rotations amounts to a
    tuple of directions with an isometry from the class representative. -/
@[expose] public section
noncomputable section
namespace Pollock.Stabilizer

def places (A : ℕ) := flag A 3 + flag A 5 + flag A 13 + flag A 19

abbrev Choices (A : ℕ) := Fin (places A) → Fin 2

abbrev Directions (A r : ℕ) := Fin r ×
  (Fin (flag A 3) → Fin 4) × (Fin (flag A 5) → Fin 6) ×
  (Fin (flag A 13) → Fin 14) × (Fin (flag A 19) → Fin 20)

theorem choices (A : ℕ) : Nat.card (Choices A) = 2 ^ places A := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]

theorem directions (A r : ℕ) : Nat.card (Directions A r) =
    r * (2^places A) * (2^flag A 19) * H A := by
  simp only [Directions,Nat.card_prod,Nat.card_fun,Nat.card_fin]
  unfold H places
  rw [show 4 = 2*2 from rfl,show 6 = 2*3 from rfl,show 14 = 2*7 from rfl,
    show 20 = 2*2*5 from rfl]
  simp only [mul_pow,pow_add]
  ring

theorem directions_pos (A : ℕ) {r : ℕ} (h : 0 < r) : 0 < Nat.card (Directions A r) := by
  rw [directions]
  unfold H
  positivity

structure Transport (A r d : ℕ) (s : Fin (d+1) → ℕ) (μ : Fin (d+1) → ℝ) where
  diagram : Hurwitz.Diagram (Directions A r) (Fin (d+1)) (Choices A) s
  probability : ∀ x, μ x * Nat.card (Directions A r) = Nat.card {t // diagram.target t = x}

namespace Transport
variable {A r d : ℕ} {s : Fin (d+1) → ℕ} {μ : Fin (d+1) → ℝ} (a : Transport A r d s μ)

abbrev target := a.diagram.target

def identify (x : Fin (d+1)) :
    ({t // a.target t = x} × Fin (s x)) ≃ (Fin 24 × Choices A) := a.diagram.identify x

theorem weight (x : Fin (d+1)) :
    Nat.card {t // a.target t = x} * s x = 24 * 2 ^ places A := by
  have h := Nat.card_congr (a.identify x)
  rwa [Nat.card_prod,Nat.card_fin,Nat.card_prod,Nat.card_fin,choices] at h

include a in
theorem positive (x : Fin (d+1)) : 0 < μ x := by
  have e := a.weight x
  have hp : 0 < Nat.card {t // a.target t = x} := Nat.pos_of_ne_zero fun hv => by
    rw [hv,zero_mul] at e
    exact (by positivity : 0 < 24 * 2 ^ places A).ne e
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg (Nat.card (Directions A r)))
  rw [a.probability]
  exact_mod_cast hp

include a in
theorem total (hr : 0 < r) : ∑ x, μ x = 1 := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv a.target)
  rw [Nat.card_sigma] at h
  have hp := directions_pos A hr
  apply mul_right_cancel₀ (show (Nat.card (Directions A r):ℝ) ≠ 0 by positivity)
  rw [Finset.sum_mul,one_mul]
  simp_rw [a.probability]
  exact_mod_cast h

include a in
theorem atom (x : Fin (d+1)) :
    (H A:ℝ) * μ x * (2^flag A 19 * s x:ℕ) * r = 24 := by
  have b := congrArg (fun n : ℕ => (n:ℝ)) (a.weight x)
  rw [Nat.cast_mul,← a.probability x,directions] at b
  push_cast at b ⊢
  apply mul_right_cancel₀ (by positivity : (2:ℝ)^places A ≠ 0)
  linear_combination b

theorem trace_eq :
    (∑ x, Nat.card {t // a.target t = x} * s x) = (d+1) * (24 * 2 ^ places A) := by
  simp only [a.weight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

end Transport
end Pollock.Stabilizer
