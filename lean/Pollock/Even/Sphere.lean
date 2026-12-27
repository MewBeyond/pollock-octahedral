module

public import Pollock.Even.Trace

/-! Interpret the signed square-root loops as cardinalities. The shell
    for a pure Hurwitz quaternion is integral, even at the prime two. -/
@[expose] public section
noncomputable section
namespace Pollock.Even.Sphere

def Signed (k : ℕ) := {x : ℤ | x.natAbs = k}

theorem signed_pair (k : ℕ) : Signed k = {(k:ℤ),-(k:ℤ)} := by
  ext
  simp [Signed,Int.natAbs_eq_iff]

instance signed_finite (k : ℕ) : Finite (Signed k) := by
  rw [signed_pair]
  exact ((Set.finite_singleton (-(k:ℤ))).insert _).to_subtype

theorem signed_card (k : ℕ) : Nat.card (Signed k) = signs k := by
  rw [Nat.card_coe_set_eq,signed_pair,signs]
  split
  · subst k
    simp
  exact Set.ncard_pair (by omega)

def Ring (A : Type) (f : A → ℕ) (k : ℕ) := {a : A | f a = k}

def weigh (x : ℤ) := x.natAbs*x.natAbs
def extend {A : Type} (f : A → ℕ) (x : ℤ × A) := weigh x.1 + f x.2

theorem final_set (k : ℕ) :
    Ring ℤ weigh k = if k.sqrt*k.sqrt = k then Signed k.sqrt else ∅ := by
  ext x
  unfold Ring weigh
  simp only [Set.mem_ofPred_eq]
  split
  · rename_i he
    change _ ↔ x.natAbs = k.sqrt
    constructor
    · intro h
      rw [← h,Nat.sqrt_eq]
    · intro h
      rw [h,he]
  · rename_i he
    simp only [Set.notMem_empty,iff_false]
    intro h
    apply he
    rw [← h,Nat.sqrt_eq]

instance one_finite (k : ℕ) : Finite (Ring ℤ weigh k) := by
  rw [final_set]
  split <;> infer_instance

theorem one_card (k : ℕ) : Nat.card (Ring ℤ weigh k) = finalSquare k := by
  simp only [final_set,finalSquare]
  split
  · exact signed_card _
  · simp

variable {A : Type} (f : A → ℕ) (k : ℕ)

abbrev Above (A : Type) (f : A → ℕ) (k : ℕ) :=
  Σ i : Fin (k.sqrt+1), ↥(Signed i.val) × ↥(Ring A f (k-i.val*i.val))

def peel : ↥(Ring (ℤ × A) (extend f) k) ≃ Above A f k where
  toFun x := by
    rcases x with ⟨⟨t,a⟩,h⟩
    change t.natAbs*t.natAbs + f a = k at h
    exact ⟨⟨t.natAbs,Nat.lt_succ_iff.mpr (Nat.le_sqrt.mpr (by omega))⟩,
      ⟨t,rfl⟩,⟨a,show f a = k-t.natAbs*t.natAbs by omega⟩⟩
  invFun x := by
    rcases x with ⟨i,⟨t,ht⟩,⟨a,ha⟩⟩
    change t.natAbs = i.val at ht
    change f a = k-i.val*i.val at ha
    exact ⟨(t,a),show t.natAbs*t.natAbs + f a = k by
      rw [ht,ha,Nat.add_sub_of_le (Nat.le_sqrt.mp (Nat.le_of_lt_succ i.isLt))]⟩
  left_inv x := by rcases x with ⟨⟨t,a⟩,h⟩; rfl
  right_inv x := by
    rcases x with ⟨⟨i,hi⟩,⟨t,ht⟩,⟨a,ha⟩⟩
    change t.natAbs = i at ht
    subst i
    rfl

instance extend_finite [∀ k, Finite (Ring A f k)] :
    Finite (Ring (ℤ × A) (extend f) k) := (peel f k).finite_iff.mpr inferInstance

theorem peel_card [∀ k, Finite (Ring A f k)] :
    Nat.card (Ring (ℤ × A) (extend f) k) =
      ((List.range (k.sqrt+1)).map fun i => signs i * Nat.card (Ring A f (k-i*i))).sum := by
  rw [Nat.card_congr (peel f k),Above,Nat.card_sigma]
  simp only [Nat.card_prod,signed_card]
  rw [← Finset.sum_range (n := k.sqrt+1) (fun i => signs i * Nat.card (Ring A f (k-i*i))),
    ← List.toFinset_range,List.sum_toFinset _ List.nodup_range]

abbrev Points (k : ℕ) := Ring (ℤ × ℤ × ℤ) (extend (extend weigh)) k

theorem meaning (x y z : ℤ) : (x,y,z) ∈ Points k ↔ x^2+y^2+z^2 = (k:ℤ) := by
  change x.natAbs*x.natAbs+(y.natAbs*y.natAbs+z.natAbs*z.natAbs) = k ↔ _
  rw [← Int.ofNat_inj]
  push_cast
  simp only [← sq,sq_abs,add_assoc]

theorem two_card : Nat.card (Ring (ℤ × ℤ) (extend weigh) k) = r₂ k := by
  simp only [peel_card,one_card,r₂]

theorem card : Nat.card (Points k) = r₃ k := by
  simp only [Points,peel_card (extend weigh) k,two_card,r₃]

end Pollock.Even.Sphere
