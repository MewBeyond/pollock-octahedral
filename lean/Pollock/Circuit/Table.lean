module

public import Pollock.Circuit.Returns
public import Pollock.Circuit.TwoSteps

/-! The adjacency table is read off from the first neighbors.
    The p² matrices and their returning elements are not tabulated
    in the hypotheses. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Even Moment.Paths Finset Orbit.Split

variable {A d : ℕ} {f X : Fin d → ℝ} {M : Volume A d f} {u : Target M} {v : Place}

abbrev Local (v : Place) := Orbit.Split.M ℤ_[v.p]

structure Table (u : Target M) (v : Place) (X : Fin d → ℝ) where
  T : Moment.Neighbors M v.p X
  position : Local v → M.transport.diagram.C
  base : position 1 = u.obj
  central : ∀ B, IsUnit (Matrix.det B) → position ((v.p:ℤ_[v.p]) • B) = u.obj
  test : ∀ q : Element, rat q ≠ 0 → ∀ i : Idx v,
    (proj q • u.obj = position (basis i) ↔ matchesAt M.transport.diagram.space.D u.tuple v q i)
  tally : ∀ B : Local v, B.det ≠ 0 → ∀ j,
    T.T (M.transport.diagram.index (position B)) j =
      ∑ i : Orbit.Index v.p, if M.transport.diagram.index (position (B*i.matrix ℤ_[v.p])) = j
        then 1 else 0

namespace Table
variable (R : Table u v X)

def chart : Window u v := ⟨fun i => R.position (basis i),R.test⟩

def index (B : Local v) := M.transport.diagram.index (R.position B)

theorem origin : R.index 1 = 0 := by rw [index,R.base];exact u.origin

theorem stationary : 0 < Nat.card R.chart.Returning := by
  have h : ((v.p:ℤ_[v.p]) • (1 : Local v)).det = (v.p:ℤ_[v.p])^2 := by
    simp
  obtain ⟨i,B,d,b⟩ := Orbit.Hermite.exists_rep _ h
  rw [Matrix.smul_mul,one_mul] at b
  refine Nat.card_pos_iff.mpr ⟨⟨i,?_⟩,inferInstance⟩
  change R.index (i.matrix _) = 0
  rw [index,← b,R.central B (by rw [d];exact isUnit_one)]
  exact u.origin

def hit (B : Local v) : ℕ := if R.index B = 0 then 1 else 0

theorem row (j : Fin (d+1)) :
    R.T.T 0 j = ∑ i : Orbit.Index v.p, if R.index (i.matrix _) = j then 1 else 0 := by
  have e := R.tally 1 (by simp) j
  change R.T.T (R.index 1) j = _ at e
  rw [R.origin] at e
  simp only [one_mul] at e
  exact e

theorem pairs : R.T.loops =
    ∑ i : Orbit.Index v.p, ∑ j : Orbit.Index v.p, R.hit (i.matrix _ * j.matrix _) := by
  unfold Moment.Neighbors.loops
  simp_rw [R.row,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact R.tally _ (by
    rw [Orbit.Index.determinant]
    exact Nat.cast_ne_zero.mpr v.prime.ne_zero) _

theorem hits : ∑ i : Idx v, R.hit (basis i) = Nat.card R.chart.Returning := by
  rw [Window.Returning,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  rfl

theorem center (b : ℕ) : R.hit (Orbit.Powers.upper v.p 1 1 (v.p*b)) = 1 := by
  rw [central_basis,hit,index,R.central]
  · exact ite_eq_left u.origin
  · simp [Orbit.Powers.upper,Matrix.det_fin_two]

theorem counted : R.T.loops = Nat.card R.chart.Returning + v.p := by
  have h := twoSteps (p := v.p) (fun B => (R.hit B:ℂ))
    (by intro b;rw [R.center,show R.hit 1 = 1 by simp [hit,R.origin]])
  rw [show R.hit 1 = 1 by simp [hit,R.origin],Nat.cast_one,mul_one] at h
  rw [R.pairs,← R.hits]
  exact_mod_cast h

end Table
end Pollock.Circuit
