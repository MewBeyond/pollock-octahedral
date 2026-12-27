module

public import Pollock.Poisson.Identity
public import Pollock.Sharp.Series
public import Pollock.Sharp.Sum
public import Pollock.Periods

/-! Four unrounded inequalities derived from the Guinand–Weil identities.
    The roots are those of the same packet used in the smooth-scale result.
    All four critical-line hypotheses are applied separately. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Finset

theorem power_sum {A D q : ℕ} (K : Kernels) (B : Chandee.LocalData A D q)
    (adj χ : ℕ → ℝ) (p : ℕ) :
    powers (power K B adj χ) p =
      powers (stdTerm K 121 B.c) p + powers (stdTerm K 900 B.ct) p +
      powers (negTerm K adj) p + 2*powers (negTerm K χ) p := by
  unfold powers
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split
  · unfold power stdTerm negTerm
    ring
  · ring

theorem joint_sum {A D q : ℕ} (K : Kernels) (B : Chandee.LocalData A D q) (adj χ : ℕ → ℝ) :
    polynomial K B adj χ =
      sumAll (stdTerm K 121 B.c) + sumAll (stdTerm K 900 B.ct) +
      sumAll (negTerm K adj) + 2*sumAll (negTerm K χ) := by
  unfold sumAll polynomial
  simp_rw [power_sum]
  simp only [sum_add_distrib,← mul_sum]
  ring

variable {F : LFamily} {m : ℕ} {q : Shape m}

def etaCoeff (P : Packet F q) (n : ℕ) := (P.eta (n : ZMod (Delta q))).re

structure ExplicitFormula (K : Kernels) (P : Packet F q) : Prop where
  roots : ∀ i, Roots (P.data i) (P.dyadic i) (P.adjRoots i) (etaCoeff P)
  standard : ∀ i, CriticalLine (F.std (P.basis i)) → F.std (P.basis i) (1/2) ≠ 0 →
    Real.log ‖F.std (P.basis i) (1/2)‖ ≤
      centralCost 121 (L 14820/2) + sumAll (stdTerm K 121 (P.data i).c)
  twisted : ∀ i, CriticalLine (F.twist (P.basis i) P.eta) →
    F.twist (P.basis i) P.eta (1/2) ≠ 0 →
    Real.log ‖F.twist (P.basis i) P.eta (1/2)‖ ≤
      centralCost 900 (L (Delta q)) + sumAll (stdTerm K 900 (P.data i).ct)
  adjoint : ∀ i, CriticalLine (F.adj (P.basis i)) →
    -Real.log ‖F.adj (P.basis i) 1‖ ≤
      edgeRate * L 14820 + sumAll (negTerm K (P.adjRoots i))
  character : CriticalLine P.eta.LFunction →
    -Real.log ‖P.eta.LFunction 1‖ ≤
      edgeRate * (L (Delta q)/2) + sumAll (negTerm K (etaCoeff P))

theorem packet_level (P : Packet F q) (i : Fin P.d) : L (P.level i) ≤ L 14820 :=
  Lmono (P.data i).q_pos (Nat.le_of_dvd (by decide) (conductor_dvd P i))

theorem Identities.formula (P : Packet F q) :
    ExplicitFormula Series.concrete P where
  roots i := by
    have h := dataRoots (P.data i) rfl
    rw [P.value_eq i] at h
    exact h
  standard i g h := by
    exact Poisson.central_value (X := 121) (b := (P.data i).c) (by decide) (by decide)
      (((P.baseSource i).source g).trace g (by decide)) g h
      (div_le_div_of_nonneg_right (packet_level P i) (by norm_num))
  twisted i g h := by
    exact Poisson.central_value (X := 900) (b := (P.data i).ct) (by decide) (by decide)
      (((P.twistSource i).source g).trace g (by decide)) g h (le_of_eq (P.data i).qt_log)
  adjoint i g := by
    let T : Explicit.Source .adjoint (L (P.data i).qa/2) (F.adj (P.basis i))
        (fun p k => P.adjRoots i (p^k)) :=
      ⟨((P.adjCompletion i).spectrum g).some,(P.adjCompletion i).regular,(P.adjDerivative i).euler⟩
    exact Poisson.edge_value (b := P.adjRoots i) (T.trace g (by decide)) g
      ((P.data i).qa_log.trans (packet_level P i))
  character g := by
    let T : Explicit.Source .character (L (Delta q)/2)
        P.eta.LFunction (fun p k => etaCoeff P (p^k)) :=
      ⟨P.etaSpectrum g,Poisson.odd_regular (Kronecker.odd _ _),(Explicit.dirichlet P.eta).euler⟩
    exact Poisson.edge_value (b := etaCoeff P) (T.trace g (by decide)) g le_rfl

abbrev Input (F : LFamily) : Prop := PeriodInput F

theorem forget (h : Input F) : PeriodInput F := h

theorem ExplicitFormula.period {K : Kernels} {P : Packet F q} (e : ExplicitFormula K P)
    (g : GRH F) (i : Fin P.d) (hp : P.period i ≠ 0) :
    Real.log (P.period i ^ 2) ≤
      0.95+0.46+0.56+6.85-0.289*L (Delta q)+weighted q.A (-0.04) 0.28 0.68 0.75 := by
  have lev := conductor_dvd P i
  obtain ⟨sf,st⟩ := period_nonzero P i hp
  have b := e.standard i (g.standard lev _) sf
  have t := e.twisted i (g.twists lev _ P.eta P.quadratic) st
  have a := e.adjoint i (g.symmetricSquares lev _)
  have h := e.character (g.dirichlet P.eta)
  have c := total_cost (Delta q) (Nat.pos_of_ne_zero (NeZero.ne _))
  have s := (e.roots i).total_bound K
  have p := period_log P i hp
  unfold Packet.badLog at p
  unfold cost at c
  rw [joint_sum] at s
  linarith only [b,t,a,h,c,s,p]

end Pollock.Sharp
