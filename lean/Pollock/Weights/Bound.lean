module

public import Pollock.Weights.Partition

/-! Uniform rational stabilizer bounds. A color class in the
    full stabilizer consists of mutually perpendicular quaternions. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

variable {A : ℕ} {C : Type} [MulAction G C] {D : Base} {t : Tuples A}

abbrev GroupAt (o : C) := {g : G // g • o = o}

def At (o : C) (b : Bool) (D : Base) (t : Tuples A) :=
  ∀ q, rat q ≠ 0 → proj q • o = o →
    lattices D q t ∧ (b = true → ∃ i, act (proj q) i = i)

theorem packet {o : C} {b : Bool} [Finite (GroupAt o)] (ha : A ∣ 3705)
    (L : At o b D t) : Nat.card (GroupAt o) ≤ Fintype.card (Colors A b) * 4 := by
  choose x hx ex using fun g : GroupAt o => has_primitive g.val
  have sf' (g : GroupAt o) : Squarefree (size (x g)) := by
    have h := (L (x g) (hx g).1 (by rw [ex];exact g.property)).1
    exact sf ha (Edges.restrict _ _ _ ha (hx g) ((lattices_iff _ _ _ (hx g)).mp h)).1
  apply count (fun g => color A b (x g))
  intro k
  apply four (fun i => x i.val) (fun i => (hx i.val).1)
  intro i j ne
  obtain ⟨z,hz,ez⟩ := has_primitive (i.val.val⁻¹ * j.val.val)
  have h : proj z • o = o := by
    rw [ez,mul_smul,j.val.property]
    exact (congrArg (fun u => i.val.val⁻¹ • u) i.val.property.symm).trans (inv_smul_smul _ _)
  have n : proj z ≠ 1 := by
    rw [ne_eq,ez,inv_mul_eq_one]
    exact fun e => ne (Subtype.ext (Subtype.ext e))
  obtain ⟨a,m⟩ := L z hz.1 h
  obtain ⟨e,d⟩ := (criteria _ _ _ ha hz).mp ((lattices_iff _ _ _ hz).mp a)
  exact orthogonal ha e d n (sf' i.val) (sf' j.val) hz.1 (by rw [ex,ex,ez]) m
    (i.property.trans j.property.symm)

theorem marked {o : C} [Finite (GroupAt o)] (ha : A ∣ 3705) (h : At o true D t) :
    2^flag A 19 * Nat.card (GroupAt o) ≤ 8 := by
  have e := packet ha h
  by_cases u : 19 ∣ A <;> simp [Colors,flag,u] at e ⊢ <;> omega

theorem unmarked {o : C} [Finite (GroupAt o)] (ha : A ∣ 3705) (h : At o false D t) :
    2^flag A 19 * Nat.card (GroupAt o) * 3^flag A 5 ≤ 24 := by
  have e := packet ha h
  by_cases u : 19 ∣ A <;> by_cases v : 5 ∣ A <;>
    simp [Colors,flag,u,v] at e ⊢ <;> omega

end Pollock.Weights
