module

public import Pollock.Explicit.Pairing

/-! The smoothed identity on the standard and twisted real rays. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

namespace Source
open Chandee.Contour

variable {X q : ℕ} {c : Chandee.Coeff} {F : ℂ → ℂ}
    (T : Source .standard (L q/2) F (fun p k => 2*c p k)) (g : CriticalLine F)

include g in
theorem residues (hx : 1 < X) {u : ℝ} (hu : 0 < u) :
    -realSlope F u = (∑' i, cut c X u i) +
      (deriv (realSlope F) u + (∑' j, ordinary T.spectrum (L X) u j) +
        (∑' j, trivial (L X) u j)) / L X := by
  have hl := Chandee.Lpos hx
  obtain ⟨G,P,hG,hP,hZ⟩ := (Resolvent.identity (T.ray g) hl hu).trace
  have hp : HasSum (cut c X u) (P / L X) := by
    refine (hP.div_const (L X)).congr_fun (fun i => ?_)
    rw [eq_div_iff hl.ne',mul_comm]
    exact (Resolvent.prime c hx u i).symm
  have hg : HasSum (Arch.standard.term (Resolvent.test (L X) u)) G :=
    hG.prod_fiberwise (fun j => hasSum_fintype _)
  simp only [terms,zero_mul,zero_add,Resolvent.test_zero hl] at hZ
  have he := (hZ.sub hg).unique (Resolvent.sum T.spectrum T.regular g hx hu)
  rw [hp.tsum_eq,← add_div,eq_div_iff hl.ne']
  linarith only [he]

/-- The smoothed formula (Chandee's residue identity), constructed on
    the same list with multiplicity as the Hadamard partial fractions. -/
def contour (hx : 1 < X) : Chandee.Contour.Formula q X F c where
  spectrum := T.spectrum
  regular := T.regular
  residues _ hu _ := T.residues g hx
    (lt_trans (show 0 < a X by have := Chandee.Lpos hx;unfold a;positivity) hu)

end Source

end Pollock.Explicit
