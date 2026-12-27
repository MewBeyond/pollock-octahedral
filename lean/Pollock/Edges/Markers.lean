module

public import Pollock.Edges.Partition

/-! Reorder the trace slices into the finite sums used for the four
    dimension computations. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Pollock.Even.Based
variable {A : ℕ}

def reorder : (Σ i : Tag A, Content i) ≃ Markers A where
  toFun
    | ⟨.one s,x⟩ => .inl (s,.inl x)
    | ⟨.third s,x⟩ => .inl (s,.inr (.inl x))
    | ⟨.fourth s,x⟩ => .inl (s,.inr (.inr (.inl x)))
    | ⟨.sixth s j,x⟩ => .inl (s,.inr (.inr (.inr (j,x))))
    | ⟨.pure k,x⟩ => .inr ⟨k,.inl x⟩
    | ⟨.even k,x⟩ => .inr ⟨k,.inr x⟩
  invFun
    | .inl (s,.inl x) => ⟨.one s,x⟩
    | .inl (s,.inr (.inl x)) => ⟨.third s,x⟩
    | .inl (s,.inr (.inr (.inl x))) => ⟨.fourth s,x⟩
    | .inl (s,.inr (.inr (.inr (j,x)))) => ⟨.sixth s j,x⟩
    | .inr ⟨k,.inl x⟩ => ⟨.pure k,x⟩
    | .inr ⟨k,.inr x⟩ => ⟨.even k,x⟩
  left_inv := by rintro ⟨i,x⟩;cases i <;> rfl
  right_inv := by
    rintro (⟨s,x|x|x|⟨j,x⟩⟩|⟨k,x|x⟩) <;> rfl

def markers (D : Base) (ha : A ∣ 3705) (labels : Tuples A ≃ Stabilizer.Directions A 1) :
    Sheet D A ≃ Markers A :=
  (partition D ha).trans ((Equiv.sigmaCongrRight (pages D ha labels)).trans reorder)

end Pollock.Edges
