module

public import Pollock.Moment.Walk

/-! Exact meaning of the signed enumeration at a fixed absolute
    value of the trace and the three dot products. -/
@[expose] public section
namespace Pollock.Moment.Paths
open Pollock.Even

abbrev Row := ℤ × ℤ × ℤ × ℤ

theorem signed_iff (n : ℕ) (u : ℤ) : u ∈ signed n ↔ u.natAbs = n := by
  unfold signed
  split
  · subst n
    simp
  · simp [Int.natAbs_eq_iff]

theorem signed_distinct (n : ℕ) : (signed n).Nodup := by
  unfold signed
  split
  · simp
  · simp
    omega

theorem signed_length (n : ℕ) : (signed n).length = signs n := by
  unfold signed signs
  split <;> rfl

theorem filtered {α β : Type} (s : List α) (t : List β) (f : α × β → Bool) :
    ((s ×ˢ t).filter f).length =
      (s.map fun x => (t.filter fun y => f (x,y)).length).sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have he : (x::xs) ×ˢ t = t.map (Prod.mk x) ++ (xs ×ˢ t) := rfl
    rw [he, List.filter_append, List.length_append, ih, List.map_cons,
      List.sum_cons, List.filter_map, List.length_map]
    rfl

def signsAt (t x y z : ℕ) : List Row :=
  signed t ×ˢ ((signed x ×ˢ (signed y ×ˢ signed z)).filter fun a =>
    latticeTest t a.1 a.2.1 a.2.2)

theorem sign_length (t x y z : ℕ) : (signsAt t x y z).length = countSigns t x y z := by
  unfold signsAt countSigns
  simp only [List.length_product, signed_length, filtered]

theorem sign_distinct (t x y z : ℕ) : (signsAt t x y z).Nodup :=
  (signed_distinct t).product (List.Nodup.filter _
    ((signed_distinct x).product ((signed_distinct y).product (signed_distinct z))))

theorem sign_iff (t x y z : ℕ) (u a b c : ℤ) :
    (u,a,b,c) ∈ signsAt t x y z ↔
      u.natAbs = t ∧ a.natAbs = x ∧ b.natAbs = y ∧ c.natAbs = z ∧
      latticeTest u.natAbs a b c = true := by
  simp only [signsAt,List.mem_product,List.mem_filter,signed_iff]
  constructor
  · rintro ⟨h,⟨e,f,g⟩,w⟩
    exact ⟨h,e,f,g,h.symm ▸ w⟩
  · rintro ⟨h,e,f,g,w⟩
    exact ⟨h,⟨e,f,g⟩,h ▸ w⟩

/-- Separate successive nonnegative magnitudes, including zero. -/
theorem distinct_range {α : Type} (n : ℕ) {d : ℕ} (hd : 0 < d)
    (f : ℕ → List α) (label : α → ℕ)
    (h : ∀ i r, r ∈ f i → label r = d*i) (hf : ∀ i, (f i).Nodup) :
    ((List.range (n+1)).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => hf i, ?_⟩
  apply List.Pairwise.imp _ List.nodup_range
  intro i j hij
  apply List.disjoint_left.mpr
  intro r hi hj
  exact hij (Nat.eq_of_mul_eq_mul_left hd ((h i r hi).symm.trans (h j r hj)))

end Pollock.Moment.Paths
