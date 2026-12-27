module

public import Pollock.Circuit.Table

/-! Index the noncentral returning vertices. The equivalence for
    walks is a relabeling by finite cardinality. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit.Table
open Hurwitz Edges Pollock.Even Moment.Paths

variable {A d : ℕ} {f X : Fin d → ℝ} {M : Volume A d f} {u : Target M} {v : Place}

def finiteChange {Y Z : Type} [Finite Y] [Finite Z] (h : Nat.card Y = Nat.card Z) : Y ≃ Z :=
  (Finite.equivFinOfCardEq h).trans (Finite.equivFin Z).symm

variable (R : Table u v X)

abbrev Other := Fin (Nat.card R.chart.Returning - 1)

def split : R.chart.Returning ≃ Fin 1 ⊕ R.Other :=
  finiteChange (by
    rw [Nat.card_sum,Nat.card_fin,Other,Nat.card_fin]
    have := R.stationary
    omega)

def back : Walks R.T ≃ Fin (v.p+1) ⊕ R.Other :=
  finiteChange (by
    rw [walk_card,R.counted,Nat.card_sum,Nat.card_fin,Other,Nat.card_fin]
    have := R.stationary
    omega)

include R in
def fibers (ha : A ∣ 3705) (hp : v.p.Coprime (2*A)) : Fibers M v.p X where
  T := R.T
  V := R.Other
  vertices := inferInstance
  paths := R.back
  lifts := (R.chart.carries ha hp).trans (R.split.prodCongr (Equiv.refl _))

end Pollock.Circuit.Table
