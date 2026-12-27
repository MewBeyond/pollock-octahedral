module

public import Pollock.Orbit.Atlas

/-! Neighbor counts on a double coset space. No adjacency matrix
    or choice of representatives for individual walks is required. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Action Finset

variable {A d p s : ℕ} [Fact p.Prime] {v : Valid A s}
    (X : Chart v d) (D : Data ℤ_[p])

def row (a : Action) (j : Fin (d+1)) : ℕ :=
  ∑ i : Index p, if X.label (a * hop D i) = j then 1 else 0

theorem degree (a : Action) : ∑ j, row X D a j = p+1 := by
  unfold row
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Index.count,Nat.Prime.divisors (Fact.out : p.Prime)]
  rw [sum_insert (by simpa only [mem_singleton] using (Fact.out : p.Prime).ne_one.symm),
    sum_singleton,add_comm]

theorem row_sum (a : Action) (f : Fin (d+1) → ℂ) :
    ∑ j, (row X D a j:ℂ) * f j = ∑ i : Index p, f (X.label (a*hop D i)) := by
  simp only [row,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,
    one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem row_eq (ho : p%2=1) (hn : ¬p ∣ A) (a : Action) (ha : Restricted a)
    (j : Fin (d+1)) : row X D (X.rep (X.label a)) j = row X D a j := by
  obtain ⟨σ,e⟩ := shuffle D X.subgroups v.level ho hn (X.realizes ha)
  unfold row
  rw [← Equiv.sum_comp σ (fun i => if X.label (X.rep (X.label a) * hop D i) = j then 1 else 0)]
  apply sum_congr rfl
  intro i _
  rw [X.congruent (ha.mul (restricted_hop _ _)) ((X.valid _).mul (restricted_hop _ _)) (e i)]

theorem real_row (f : Fin (d+1) → ℝ) (z : ℝ)
    (h : X.Equation D (fun x => (f x:ℂ)) (z:ℂ)) (j : Fin (d+1)) :
    ∑ i, (row X D (X.rep j) i:ℝ) * f i = z * f j := by
  apply Complex.ofReal_injective
  push_cast
  exact (row_sum X D (X.rep j) (fun x => (f x:ℂ))).trans (h j)

end Pollock.Canonical
