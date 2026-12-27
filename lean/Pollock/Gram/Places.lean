module

public import Pollock.Gram.Construct
public import Pollock.Gram.Obstruction

/-! Ramification tests by exact reduction modulo 8, 9, 25 and 49. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
def Ram (d p : ℤ) : Prop :=
  (p=2 ∧ (d=1 ∨ d=15 ∨ d=21)) ∨ (p=3 ∨ p=5 ∨ p=7) ∧ p ∣ d

instance (d p : ℤ) : Decidable (Ram d p) := by unfold Ram;infer_instance

def precision (p : ℤ) : ℤ := if p=2 then 8 else p^2

def Need (d p n : ℤ) : Prop :=
  if p=2 then (d*n)%8 ≠ 7 else
    p ∣ n → ¬ p^2 ∣ n → NS p (-(d/p)*(n/p))

instance (d p n : ℤ) : Decidable (Need d p n) := by unfold Need;split <;> infer_instance

def grid (p : ℤ) : ℤ := if p=2 then 4 else p

def Inspect (d p : ℤ) : Prop :=
  ∀ i j k : Fin (grid p).toNat,
    let s : V := ⟨i.val,j.val,k.val⟩
    let n := (base d).q s
    ((p=2 ∨ p ∣ n) → Fixed (base d) (grid p) p s) ∧
    (p^2 ∣ n → p ∣ s.a ∧ p ∣ s.b ∧ p ∣ s.c) ∧ Need d p n

instance (d p : ℤ) : Decidable (Inspect d p) := by
  unfold Inspect
  infer_instance

set_option maxHeartbeats 1500000 in
theorem check_places : ∀ d ∈ ([1,3,5,15,21] : List ℤ), ∀ p ∈ ([2,3,5,7] : List ℤ),
    Ram d p → Inspect d p := by decide +kernel

end Pollock.Gram
