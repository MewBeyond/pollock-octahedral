module

public import Pollock.Even.Hypothesis
public import Pollock.Even.Sum
public import Pollock.Even.Margin
public import Pollock.Sharp.Explicit
public import Pollock.Sharp.Imprimitive

/-! The same external period formula and completions, in the variant with
    full dyadic group. Every level now divides 7410. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Sharp

variable {r b : ℕ}

instance disc_nonzero [NeZero b] (q : Shape r) : NeZero (disc b q) :=
  ⟨by have := q.ap; have := q.tp; have := NeZero.pos b; unfold disc; positivity⟩

def fieldChar (b : ℕ) [NeZero b] (q : Shape r) : DirichletCharacter ℂ (disc b q) :=
  Kronecker.atLevel (Kronecker.level_pos q (NeZero.pos b)) (by unfold disc;ring)

theorem primitive [NeZero b] (q : Shape r) (hc : choice b r) : (fieldChar b q).IsPrimitive := by
  rcases ramified q hc with ⟨rfl,h⟩|⟨rfl,_⟩
  · unfold fieldChar
    apply Kronecker.fundamental
    · simpa using (Kronecker.radical q).1
    exact Or.inl (by simpa)
  exact Kronecker.fundamental _ _ (Kronecker.twice q).1 (Or.inr (Kronecker.twice q).2)

theorem dyadic_level [NeZero b] (q : Shape r) (hc : choice b r) :
    (4*b ∣ (fieldChar b q).conductor) ∧ ¬ (8*b ∣ (fieldChar b q).conductor) := by
  rw [show (fieldChar b q).conductor = disc b q from primitive q hc,disc,mul_assoc]
  refine ⟨dvd_mul_right _ _,?_⟩
  have ho := Nat.odd_iff.mp (Kronecker.radical q).2
  rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

structure Family (F : LFamily) (b : ℕ) [NeZero b] (q : Shape r) where
  valid : choice b r
  d : ℕ
  value : Fin d → ℝ
  X : Orbit.Chart (Orbit.unmarked q) d
  frame : Orbit.Frame (Canonical.plainMass (Orbit.divisor q) X) value
  level : Fin d → ℕ
  basis : (i : Fin d) → F.Newform (level i)
  data : (i : Fin d) → Chandee.LocalData q.A (disc b q) (level i)
  unmarked : ∀ i, (data i).twoData.full = true
  degree : Toric.Equations X frame (fun i p => 2*(data i).c p 1)
  adjCompletion : ∀ i, Jensen.Completed .adjoint (L (data i).qa/2) (F.adj (basis i))
  adjDerivative : ∀ i, Explicit.Derivative (F.adj (basis i)) (data i).adj
  baseSource : ∀ i, Jensen.LData .standard (L (level i)/2)
    (F.std (basis i)) (fun p k => 2*(data i).c p k)
  twistSource : ∀ i, Jensen.LData .standard (L (data i).qt/2)
    (F.twist (basis i) (fieldChar b q)) (fun p k => 2*(data i).ct p k)
  cst : ∀ i, Toric.period (Toric.even q (ramified q valid)) X frame i ≠ 0 →
    Torus.CST.Formula X.subgroups (b*q.A*q.t) (data i)
      (Toric.period (Toric.even q (ramified q valid)) X frame i)
      (‖F.std (basis i) (1/2)‖ * ‖F.twist (basis i) (fieldChar b q) (1/2)‖)
      ‖F.adj (basis i) 1‖ ‖(fieldChar b q).LFunction 1‖

variable {F : LFamily} {q : Shape r} [NeZero b]

def Family.period (P : Family F b q) : Fin P.d → ℝ :=
  Toric.period (Toric.even q (ramified q P.valid)) P.X P.frame

def Family.translations (P : Family F b q) :
    Orbit.Expansion P.X P.frame P.period (b*q.A*q.t) (fun i p => 2*(P.data i).c p 1) :=
  Toric.expansion (Toric.even q (ramified q P.valid)) P.X P.frame P.degree

def Family.measure (P : Family F b q) : Volume q.A P.d P.value :=
  Canonical.volume (Orbit.divisor q) P.X P.frame

def Family.hecke (P : Family F b q) (i : Fin P.d) :=
  Chandee.Tower.eigenvalue q (P.data i)

def Family.operator (P : Family F b q) (i : Fin P.d) :
    HeckeAction q.s (P.hecke i) := Chandee.Tower.action q (P.data i)

theorem Family.matchRoot (P : Family F b q) (i : Fin P.d) (p : ℕ)
    (h : p ∈ q.s.primeFactors) :
    (P.operator i).alpha p + ((P.operator i).alpha p)⁻¹ = ((2*(P.data i).c p 1:ℝ):ℂ) :=
  Chandee.Tower.same_root q (P.data i) h

def Family.samples (P : Family F b q) :
    Orbit.Samples P.measure.frame P.period P.hecke (b*q.A*q.t) q.A q.s :=
  (P.translations.restrict P.operator P.matchRoot).samples (by have := q.ap; have := q.tp; have := NeZero.pos b; positivity)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem Family.waldspurger (P : Family F b q) (i : Fin P.d) (hp : P.period i ≠ 0) :
    Torus.Identity (P.data i) (P.data i).twoData.τ (P.period i)
      (‖F.std (P.basis i) (1/2)‖ * ‖F.twist (P.basis i) (fieldChar b q) (1/2)‖)
      ‖F.adj (P.basis i) 1‖ ‖(fieldChar b q).LFunction 1‖ := by
  have hv := ramified q P.valid
  refine Torus.CST.evaluate (P.cst i hp) (Orbit.unmarked q).level
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (Kronecker.level_pos q (NeZero.pos b)) ?_
    (dvd_refl _) (Orbit.even_seed hv) (by unfold disc;ring)
  rcases hv with ⟨rfl,_⟩|⟨rfl,_⟩
  · simpa using (Kronecker.radical q).1
  exact (Kronecker.twice q).1

theorem Family.adj_ne (P : Family F b q) (i : Fin P.d) :
    F.adj (P.basis i) 1 ≠ 0 := (P.adjCompletion i).regular.at_one

def Family.eta (_P : Family F b q) := fieldChar b q

def Family.adjRoots (P : Family F b q) (i : Fin P.d) := (P.data i).adj

theorem Family.value_eq (P : Family F b q) (i : Fin P.d) :
    (P.data i).value = fun n : ℕ => (P.eta (n : ZMod (disc b q))).re := by
  have eq : (P.data i).eta = P.eta := (P.data i).eta_eq _ _
  funext n
  rw [Chandee.LocalData.value,eq]

theorem Family.quadratic (P : Family F b q) : P.eta ^ 2 = 1 :=
  Kronecker.quadratic _ _

def Family.etaSpectrum (P : Family F b q) (g : CriticalLine P.eta.LFunction) :
    Poisson.Spectrum .character (L (disc b q)/2) P.eta.LFunction :=
  Jensen.Chi.oddSpectrum (primitive q P.valid) (MulChar.isQuadratic_iff_sq_eq_one.mpr P.quadratic)
    (Kronecker.odd _ _) g

theorem Family.edge_ne (P : Family F b q) : P.eta.LFunction 1 ≠ 0 :=
  Kronecker.nonzero _ _

theorem Family.divides (P : Family F b q) (i : Fin P.d) : P.level i ∣ 2*q.A :=
  (P.data i).twoData.squarefree_level (P.unmarked i)

theorem Family.even (P : Family F b q) (i : Fin P.d) : 2 ∣ P.level i :=
  (P.data i).twoData.even

theorem Family.steinberg (P : Family F b q) (i : Fin P.d) :
    (P.data i).twoData.τ = .steinberg :=
  ((P.data i).twoData.unmarked (P.unmarked i)).1

def etaCoeff (P : Family F b q) (n : ℕ) := (P.eta (n : ZMod (disc b q))).re

structure Formula (K : Kernels) (P : Family F b q) : Prop where
  roots : ∀ i, Euler (P.data i) (P.adjRoots i) (etaCoeff P)
  standard : ∀ i, CriticalLine (F.std (P.basis i)) → F.std (P.basis i) (1/2) ≠ 0 →
    Real.log ‖F.std (P.basis i) (1/2)‖ ≤
      centralCost 121 (L (P.level i)/2) + sumAll (stdTerm K 121 (P.data i).c)
  twisted : ∀ i, CriticalLine (F.twist (P.basis i) P.eta) →
    F.twist (P.basis i) P.eta (1/2) ≠ 0 →
    Real.log ‖F.twist (P.basis i) P.eta (1/2)‖ ≤
      centralCost 900 (L (disc b q)) + sumAll (stdTerm K 900 (P.data i).ct)
  adjoint : ∀ i, CriticalLine (F.adj (P.basis i)) →
    -Real.log ‖F.adj (P.basis i) 1‖ ≤
      edgeRate * L (P.level i) + sumAll (negTerm K (P.adjRoots i))
  character : CriticalLine P.eta.LFunction →
    -Real.log ‖P.eta.LFunction 1‖ ≤
      edgeRate * (L (disc b q)/2) + sumAll (negTerm K (etaCoeff P))

theorem Identities.formula (P : Family F b q) :
    Formula Series.concrete P where
  roots i := by
    have h := dataEuler (P.data i) (P.steinberg i)
    rw [P.value_eq i] at h
    exact h
  standard i g h := by
    exact Poisson.central_value (X := 121) (b := (P.data i).c) (by decide) (by decide)
      (((P.baseSource i).source g).trace g (by decide)) g h
      le_rfl
  twisted i g h := by
    exact Poisson.central_value (X := 900) (b := (P.data i).ct) (by decide) (by decide)
      (((P.twistSource i).source g).trace g (by decide)) g h (le_of_eq (P.data i).qt_log)
  adjoint i g := by
    let T : Explicit.Source .adjoint (L (P.data i).qa/2) (F.adj (P.basis i))
        (fun p k => P.adjRoots i (p^k)) :=
      ⟨((P.adjCompletion i).spectrum g).some,(P.adjCompletion i).regular,(P.adjDerivative i).euler⟩
    exact Poisson.edge_value (b := P.adjRoots i) (T.trace g (by decide)) g
      (P.data i).qa_log
  character g := by
    let T : Explicit.Source .character (L (disc b q)/2)
        P.eta.LFunction (fun p k => etaCoeff P (p^k)) :=
      ⟨P.etaSpectrum g,Poisson.odd_regular (Kronecker.odd _ _),(Explicit.dirichlet P.eta).euler⟩
    exact Poisson.edge_value (b := etaCoeff P) (T.trace g (by decide)) g le_rfl

def Input (F : LFamily) : Prop :=
  ∀ {r b : ℕ} [NeZero b], choice b r → ∀ q : Shape r,
    Nonempty (Family F b q)

theorem small_level (P : Family F b q) (i : Fin P.d) : P.level i ∣ 7410 := by
  apply dvd_trans (P.divides i)
  exact ⟨q.g,by rw [mul_assoc,mul_comm q.A,q.level]; decide⟩

theorem period_square (P : Family F b q) (i : Fin P.d) (hp : P.period i ≠ 0) :
    P.period i ^ 2 = Real.pi^3/12 / Real.sqrt (disc b q) *
      (localTwo .steinberg * Real.exp (Chandee.badLog (P.data i))) *
      (‖F.std (P.basis i) (1/2)‖ * ‖F.twist (P.basis i) P.eta (1/2)‖) /
      ‖F.adj (P.basis i) 1‖ / ‖P.eta.LFunction 1‖^2 := by
  have hd : 0 < disc b q := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [← P.steinberg i]
  exact toric_normalization (norm_pos_iff.mpr (P.adj_ne i))
    (norm_pos_iff.mpr P.edge_ne) (by positivity)
    (Torus.reduce (norm_pos_iff.mpr (P.adj_ne i)) hd
      ⟨2*b*q.t,by unfold disc;ring⟩ (P.waldspurger i hp))

theorem period_nonzero (P : Family F b q) (i : Fin P.d) (hp : P.period i ≠ 0) :
    F.std (P.basis i) (1/2) ≠ 0 ∧ F.twist (P.basis i) P.eta (1/2) ≠ 0 := by
  have e := period_square P i hp
  constructor <;> intro hz <;> rw [hz] at e <;> simp [hp] at e

theorem period_log (P : Family F b q) (i : Fin P.d) (hp : P.period i ≠ 0) :
    Real.log ((P.period i)^2) ≤ 0.95 - L (disc b q)/2 + Chandee.badLog (P.data i) +
      Real.log ‖F.std (P.basis i) (1/2)‖ + Real.log ‖F.twist (P.basis i) P.eta (1/2)‖ -
      Real.log ‖F.adj (P.basis i) 1‖ - 2*Real.log ‖P.eta.LFunction 1‖ := by
  obtain ⟨hf,ht⟩ := period_nonzero P i hp
  have hd : 0 < disc b q := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := P.adj_ne i
  have he := P.edge_ne
  rw [period_square P i hp,dyadicFactor,one_mul,
    Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  unfold L
  push_cast
  linarith only [arch]

theorem Formula.accumulate {K : Kernels} {P : Family F b q} (e : Formula K P)
    (g : SquarefreeGRH F) (i : Fin P.d) (hp : P.period i ≠ 0)
    (S : Finset ℕ) (w : ℕ → ℝ)
    (hs : S ⊆ oddPrimes) (hx : Disjoint S (removed q.A))
    (hw : ∀ p ∈ S, powers (power K (P.data i) (P.adjRoots i) (etaCoeff P)) p + w p ≤
      quota good p - discount p) :
    Real.log (P.period i ^ 2) + (∑ p ∈ S, w p) ≤
      0.95+0.46+0.241+6.85-0.945-0.289*L (disc b q)-0.15*(8.90-L q.A)+
        weighted q.A (-0.017) 0.289 0.473 0.548 := by
  have lev := dvd_trans (small_level P i) (by decide : 7410 ∣ 14820)
  obtain ⟨sf,st⟩ := period_nonzero P i hp
  have u := e.standard i (g.standard (P.even i) (small_level P i) _) sf
  have t := e.twisted i (g.twists (P.even i) (small_level P i) _ P.eta P.quadratic) st
  have a := e.adjoint i (g.symmetricSquares (P.even i) (small_level P i) _)
  have h := e.character (g.dirichlet P.eta)
  have c := total_level (P.data i).q_pos q.ap (P.divides i) lev
    (Nat.pos_of_ne_zero (NeZero.ne (disc b q)))
  have s := (e.roots i).aggregate K S w hs hx hw
  have p := period_log P i hp
  rw [joint_sum] at s
  linarith only [u,t,a,h,c,s,p]

theorem Formula.period {K : Kernels} {P : Family F b q} (e : Formula K P)
    (g : SquarefreeGRH F) (i : Fin P.d) (hp : P.period i ≠ 0) :
    Real.log (P.period i ^ 2) ≤
      0.95+0.46+0.241+6.85-0.945-0.289*L (disc b q)-0.15*(8.90-L q.A)+
        weighted q.A (-0.017) 0.289 0.473 0.548 := by
  simpa using e.accumulate g i hp ∅ (fun _ => 0) (Finset.empty_subset _) (by simp) (by simp)

end Pollock.Even
