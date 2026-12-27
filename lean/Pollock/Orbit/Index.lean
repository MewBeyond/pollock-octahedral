module

public import Pollock.Orbit.Split
public import Pollock.Hecke
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Hermite representatives for the full index-s Hecke operator.
    No coprimality condition is placed on their entries. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Finset Matrix

abbrev Index (s : ℕ) := (d : ↥s.divisors) × Fin d.val

namespace Index

variable {s : ℕ}

def diag (i : Index s) := i.1.val
def off (i : Index s) := i.2.val
def other (i : Index s) := s / i.diag

theorem diag_pos (i : Index s) : 0 < i.diag := Nat.pos_of_mem_divisors i.1.property

theorem divides (i : Index s) : i.diag ∣ s := Nat.dvd_of_mem_divisors i.1.property

theorem positive (i : Index s) : 0 < s := (Nat.mem_divisors.mp i.1.property).2.bot_lt

theorem product (i : Index s) : i.diag * i.other = s := Nat.mul_div_cancel' i.divides

theorem other_pos (i : Index s) : 0 < i.other :=
  Nat.div_pos (Nat.le_of_dvd i.positive i.divides) i.diag_pos

theorem off_lt (i : Index s) : i.off < i.diag := i.2.isLt

theorem equal {i j : Index s} (hd : i.diag = j.diag) (ho : i.off = j.off) : i = j := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  have eq : i=j := Subtype.ext hd
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext ho)

def matrix (R : Type*) [CommRing R] (i : Index s) : Split.M R :=
  !![i.diag,i.off;0,i.other]

theorem determinant (R : Type*) [CommRing R] (i : Index s) : (i.matrix R).det = s := by
  simpa [matrix,Matrix.det_fin_two] using congrArg (Nat.cast (R := R)) i.product

theorem norm {R : Type*} [CommRing R] (i : Index s) (D : Split.Data R) :
    nrd (D.scalar (i.matrix R)) (D.vector (i.matrix R)) = s := by
  rw [D.norm,determinant R i]

theorem count : Fintype.card (Index s) = ∑ n ∈ s.divisors, n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_coe_sort s.divisors (fun x => x)

theorem geom_eq (p e : ℕ) : geom p e = ∑ j ∈ range (e+1), p^j := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [sum_range_succ',geom,ih,mul_sum,pow_zero]
    simp_rw [pow_succ']

theorem decomposition (hs : 0 < s) :
    Fintype.card (Index s) = ∏ p ∈ s.primeFactors, geom p (s.factorization p) := by
  simp_rw [geom_eq]
  exact count.trans (Nat.sum_divisors hs.ne')

theorem card_pos (hs : 0 < s) : 0 < Fintype.card (Index s) := by
  rw [decomposition hs]
  exact prod_pos fun p _ => geom_pos _ _

end Index
end Pollock.Orbit
