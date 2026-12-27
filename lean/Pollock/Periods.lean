module

public import Pollock.Canonical.Periods
public import Pollock.Torus.IntegralFormula
public import Pollock.Lattice
public import Pollock.Seed
public import Pollock.Quadratic.Discriminant
public import Pollock.Family
public import Pollock.Euler.Omissions
public import Pollock.Sharp.Imprimitive
public import Pollock.Contour.Result
public import Pollock.Explicit.Contour
public import Pollock.Explicit.Integration
public import Pollock.Jensen.Data

/-!
Interfaces for the external analytic results in the paper. The finite class set
is used with probability measure. All L-functions here are in unitary normalization.
The newform family is a parameter, not a built-in library of modular forms.
-/
@[expose] public section
noncomputable section
namespace Pollock

instance delta_nonzero {m : ℕ} (q : Shape m) : NeZero (Delta q) :=
  ⟨by have := q.ap; have := q.tp; unfold Delta; positivity⟩

/-- A real orthonormal spectral expansion, the toric formula and its local
    models. The partial fractions use the actual complex zeros.
    An atom of positive probability at the specified class supplies a vector. -/
structure Packet (F : LFamily) {m : ℕ} (q : Shape m) where
  d : ℕ
  value : Fin d → ℝ
  X : Orbit.Chart (Orbit.marked q) d
  frame : Orbit.Frame (Canonical.markedMass (Orbit.divisor q) X) value
  level : Fin d → ℕ
  basis : (i : Fin d) → F.Newform (level i)
  data : (i : Fin d) → Chandee.LocalData q.A (Delta q) (level i)
  degree : Toric.Equations X frame (fun i p => 2*(data i).c p 1)
  adjCompletion : ∀ i, Jensen.Completed .adjoint (L (data i).qa/2) (F.adj (basis i))
  adjDerivative : ∀ i, Explicit.Derivative (F.adj (basis i)) (data i).adj
  cst : ∀ i, Toric.period (Toric.odd q) X frame i ≠ 0 →
    Torus.CST.Formula X.subgroups (2*q.A*q.t) (data i)
      (Toric.period (Toric.odd q) X frame i)
      (‖F.std (basis i) (1/2)‖ * ‖F.twist (basis i) (Kronecker.oddField q) (1/2)‖)
      ‖F.adj (basis i) 1‖ ‖(Kronecker.oddField q).LFunction 1‖
  baseSource : ∀ i, Jensen.LData .standard (L (level i)/2)
    (F.std (basis i)) (fun p k => 2*(data i).c p k)
  twistSource : ∀ i, Jensen.LData .standard (L (data i).qt/2)
    (F.twist (basis i) (Kronecker.oddField q)) (fun p k => 2*(data i).ct p k)

def Packet.period {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) : Fin P.d → ℝ :=
  Toric.period (Toric.odd q) P.X P.frame

def Packet.translations {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) :
    Orbit.Expansion P.X P.frame P.period (2*q.A*q.t) (fun i p => 2*(P.data i).c p 1) :=
  Toric.expansion (Toric.odd q) P.X P.frame P.degree

def Packet.measure {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) : Mass q.A P.d P.value :=
  Canonical.measure (Orbit.divisor q) P.X P.frame

def Packet.hecke {F : LFamily} {m : ℕ} {q : Shape m}
    (P : Packet F q) (i : Fin P.d) :=
  Chandee.Tower.eigenvalue q (P.data i)

def Packet.operator {F : LFamily} {m : ℕ} {q : Shape m}
    (P : Packet F q) (i : Fin P.d) :
    HeckeAction q.s (P.hecke i) := Chandee.Tower.action q (P.data i)

theorem Packet.matchRoot {F : LFamily} {m : ℕ} {q : Shape m}
    (P : Packet F q) (i : Fin P.d) (p : ℕ)
    (h : p ∈ q.s.primeFactors) :
    (P.operator i).alpha p + ((P.operator i).alpha p)⁻¹ = ((2*(P.data i).c p 1:ℝ):ℂ) :=
  Chandee.Tower.same_root q (P.data i) h

def Packet.samples {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) :
    Orbit.Samples P.measure.frame P.period P.hecke (2*q.A*q.t) (2*q.A) q.s :=
  (P.translations.restrict P.operator P.matchRoot).samples (by have := q.ap; have := q.tp; positivity) (dvd_mul_right _ _)

theorem Packet.waldspurger {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    (i : Fin P.d) (hp : P.period i ≠ 0) :
    Torus.Identity (P.data i) (P.data i).twoData.τ (P.period i)
      (‖F.std (P.basis i) (1/2)‖ * ‖F.twist (P.basis i) (Kronecker.oddField q) (1/2)‖)
      ‖F.adj (P.basis i) 1‖ ‖(Kronecker.oddField q).LFunction 1‖ :=
  Torus.CST.evaluate (P.cst i hp) (Orbit.marked q).level (dvd_mul_right _ _)
    (Kronecker.level_pos q (by decide : 0 < 2)) (Kronecker.twice q).1 (dvd_mul_left _ _)
    (Orbit.odd_seed q) (by unfold Delta;ring)

theorem Packet.adj_ne {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :
    F.adj (P.basis i) 1 ≠ 0 := (P.adjCompletion i).regular.at_one

def Packet.eta {F : LFamily} {m : ℕ} {q : Shape m} (_P : Packet F q) :=
  Kronecker.oddField q

theorem Packet.quadratic {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) : P.eta ^ 2 = 1 :=
  Kronecker.quadratic _ _

theorem Packet.primitive {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) :
    P.eta.IsPrimitive := Kronecker.oddField_primitive q

def Packet.etaSpectrum {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    (g : CriticalLine P.eta.LFunction) :
    Poisson.Spectrum .character (L (Delta q)/2) P.eta.LFunction :=
  Jensen.Chi.oddSpectrum P.primitive (MulChar.isQuadratic_iff_sq_eq_one.mpr P.quadratic)
    (Kronecker.oddField_odd q) g

theorem Packet.edge_ne {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) :
    P.eta.LFunction 1 ≠ 0 := Kronecker.nonzero _ _

def Packet.adjRoots {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :=
  (P.data i).adj

theorem Packet.compatible {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :
    Chandee.Compatible (P.data i) (P.data i).twoData.τ (P.data i).adj :=
  (P.data i).compatible

theorem Packet.value_eq {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :
    (P.data i).value = fun n : ℕ => (P.eta (n : ZMod (Delta q))).re := by
  have eq : (P.data i).eta = P.eta := (P.data i).eta_eq _ _
  funext n
  rw [Chandee.LocalData.value,eq]

def Packet.dyadic {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :=
  (P.data i).twoData.τ

theorem Packet.divides {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :
    P.level i ∣ 4*q.A := (P.data i).twoData.divides

def Packet.badLog {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :=
  Chandee.badLog (P.data i)

def PeriodInput (F : LFamily) : Prop :=
  ∀ {m : ℕ}, m%2 = 1 → ∀ q : Shape m, Nonempty (Packet F q)

theorem conductor_dvd {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d) :
    P.level i ∣ 14820 := by
  apply dvd_trans (P.divides i)
  exact ⟨q.g,by rw [mul_assoc,mul_comm q.A,q.level]; decide⟩

/-- Separate premise for the optional, stronger bound with LLS. -/
def LLS.Bound : Prop :=
  (∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), CriticalLine χ.LFunction) →
  ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive → χ.Odd →
    10^10 ≤ d → ‖χ.LFunction 1‖⁻¹ ≤ LLS.rhs (L d)

theorem Packet.direct {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (z : GRH F) :
    -2*Real.log ‖P.eta.LFunction 1‖ ≤ 4.278 + 0.036*L (Delta q) -
      2*weighted q.A 0.336 0.199 0.073 0.049 :=
  Edge.direct (Nat.pos_of_ne_zero (NeZero.ne _)) (Edge.omissions (Kronecker.oddField_odd q)
    (MulChar.isQuadratic_iff_sq_eq_one.mpr P.quadratic)
    (by unfold Delta;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
    (by unfold Delta;exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (P.etaSpectrum (z.dirichlet P.eta)) (z.dirichlet P.eta))

theorem Packet.edge {F : LFamily} {m : ℕ} {q : Shape m}
    (P : Packet F q) (z : GRH F) (r : LLS.Bound) :
    -2*Real.log ‖P.eta.LFunction 1‖ ≤ 5.14 + 0.004*max 0 (L (Delta q)-131) :=
  Edge.character (Nat.pos_of_ne_zero (NeZero.ne _)) P.edge_ne
    (fun _ => Edge.dirichlet (Kronecker.oddField_odd q)
      (MulChar.isQuadratic_iff_sq_eq_one.mpr P.quadratic)
      (by unfold Delta; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
      (P.etaSpectrum (z.dirichlet P.eta)) (z.dirichlet P.eta)) (r z.dirichlet P.eta P.primitive
      (Kronecker.oddField_odd q))

theorem Packet.joint {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    (z : GRH F) (i : Fin P.d) (hf : F.std (P.basis i) (1/2) ≠ 0)
    (ht : F.twist (P.basis i) P.eta (1/2) ≠ 0) :
    Real.log ‖F.std (P.basis i) (1/2)‖ + P.badLog i +
      Real.log ‖F.twist (P.basis i) P.eta (1/2)‖ - Real.log ‖F.adj (P.basis i) 1‖ ≤
      2.07 - 0.70 + 9.52 - 5.308 + 3.17 + 0.221*L q.A + 0.181*L (Delta q) +
      weighted q.A 0.38 0.65 0.96 1 + weighted q.A 0.775 0.521 0.238 0.171 -
      weighted q.A 1.24 0.77 0.35 0.25 := by
  have h₁ := z.standard (conductor_dvd P i) (P.basis i)
  have h₂ := z.twists (conductor_dvd P i) (P.basis i) P.eta P.quadratic
  have hc := Chandee.base_joint (P.compatible i) q.ap
    (Chandee.Contour.estimate30 (((P.baseSource i).source h₁).contour h₁ (by decide)) h₁
      (P.data i).q_pos hf)
  have hw := Chandee.twist_joint (P.compatible i) (Nat.pos_of_ne_zero (NeZero.ne _))
    (Chandee.Contour.estimate4000 (((P.twistSource i).source h₂).contour h₂ (by decide))
      h₂ (P.data i).qt_pos ht)
  have ga := z.symmetricSquares (conductor_dvd P i) (P.basis i)
  have ha := Edge.adjoint
    (Edge.automorphic (P.data i) (P.adjCompletion i).regular
      ((P.adjCompletion i).spectrum ga).some
      ((P.adjDerivative i).expansions (P.adjCompletion i).regular) ga)
    Chandee.retained
  rw [Chandee.partition q.A] at ha
  unfold Packet.badLog Packet.eta
  linarith only [hc,hw,ha]

theorem period_square {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d)
    (hp : P.period i ≠ 0) :
    P.period i ^ 2 = Real.pi^3/12 / Real.sqrt (Delta q) *
      (localTwo (P.dyadic i) * Real.exp (P.badLog i)) *
      (‖F.std (P.basis i) (1/2)‖ * ‖F.twist (P.basis i) P.eta (1/2)‖) /
      ‖F.adj (P.basis i) 1‖ / ‖P.eta.LFunction 1‖^2 := by
  have hd : 0 < Delta q := Nat.pos_of_ne_zero (NeZero.ne _)
  exact toric_normalization (norm_pos_iff.mpr (P.adj_ne i))
    (norm_pos_iff.mpr P.edge_ne) (by positivity)
    (Torus.reduce (norm_pos_iff.mpr (P.adj_ne i)) hd
      ⟨4*q.t,by unfold Delta;ring⟩ (P.waldspurger i hp))

theorem period_nonzero {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d)
    (hp : P.period i ≠ 0) :
    F.std (P.basis i) (1/2) ≠ 0 ∧ F.twist (P.basis i) P.eta (1/2) ≠ 0 := by
  have e := period_square P i hp
  constructor <;> intro hz <;> rw [hz] at e <;> simp [hp] at e

theorem period_log {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q) (i : Fin P.d)
    (hp : P.period i ≠ 0) :
    Real.log ((P.period i)^2) ≤ 0.95 - L (Delta q)/2 + P.badLog i +
      Real.log ‖F.std (P.basis i) (1/2)‖ + Real.log ‖F.twist (P.basis i) P.eta (1/2)‖ -
      Real.log ‖F.adj (P.basis i) 1‖ - 2*Real.log ‖P.eta.LFunction 1‖ := by
  obtain ⟨hf,ht⟩ := period_nonzero P i hp
  have hd : 0 < Delta q := Nat.pos_of_ne_zero (NeZero.ne _)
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

theorem edge_slack {m : ℕ} (q : Shape m) (h : 10^40 ≤ m) :
    max 0 (L (Delta q)-131) ≤ L (Delta q)+2*L q.s-85.96-2*L q.A := by
  have base := discriminant_floor q h
  have cap := baseline_cap q
  have hs := Lnonneg q.sp
  exact max_le (by linarith) (by linarith)

theorem spectral_margin {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    (z : GRH F) (r : LLS.Bound) (hm : 10^40 ≤ m) (i : Fin P.d)
    (hp : P.period i ≠ 0) (hh : P.hecke i ≠ 0) :
    2*L (H q.A) + Real.log (P.period i ^ 2) + Real.log (P.hecke i ^ 2) ≤ -1.67947 := by
  have hw := period_log P i hp
  have hc := P.joint z i (period_nonzero P i hp).1 (period_nonzero P i hp).2
  have he := P.edge z r
  have hd := multiplier q.sp hh (P.operator i).bound
  have hi := square_inflation q
  have hl := level_floor q
  have hb := mass_ceiling q.A
  have h₁ : (flag q.A 3 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 3
  have h₂ : (flag q.A 5 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 5
  have h₃ : (flag q.A 13 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 13
  have h₄ : (flag q.A 19 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 19
  unfold weighted at hc hi hl hb
  linarith only [hw,hc,he,hd,hi,hl,hb,h₁,h₂,h₃,h₄,edge_slack q hm,
    discriminant_floor q hm,Lnonneg q.sp]

theorem direct_margin {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    (z : GRH F) (hm : 10^40 ≤ m) (i : Fin P.d)
    (hp : P.period i ≠ 0) (hh : P.hecke i ≠ 0) :
    2*L (H q.A) + Real.log (P.period i ^ 2) + Real.log (P.hecke i ^ 2) ≤ -0.73818 := by
  have hw := period_log P i hp
  have hc := P.joint z i (period_nonzero P i hp).1 (period_nonzero P i hp).2
  have he := P.direct z
  have hd := multiplier q.sp hh (P.operator i).bound
  have hi := Sharp.square_inflation q
  have hl := level_floor q
  have hb := mass_ceiling q.A
  have h₁ : 0 ≤ (flag q.A 3 : ℝ) := by positivity
  have h₂ : (flag q.A 5 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 5
  have h₃ : (flag q.A 13 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 13
  have h₄ : (flag q.A 19 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 19
  unfold weighted at hc he hi hl hb
  linarith only [hw,hc,he,hd,hi,hl,hb,h₁,h₂,h₃,h₄,discriminant_floor q hm,Lnonneg q.sp]

theorem normalized_term {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    (z : GRH F) (hm : 10^40 ≤ m) (i : Fin P.d) :
    (H q.A:ℝ)^2 * (P.period i * P.hecke i)^2 < 1 := by
  by_cases hp : P.period i = 0
  · simp [hp]
  by_cases hh : P.hecke i = 0
  · simp [hh]
  have hs := direct_margin P z hm i hp hh
  have hpos : 0 < (H q.A:ℝ) := by unfold H; positivity
  apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    mul_pow,Real.log_mul (by positivity) (by positivity),Real.log_one]
  unfold L at hs
  push_cast
  linarith

theorem hit {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    (z : GRH F) (hm : 10^40 ≤ m) : ByForm m := by
  apply Lattice.witness_form (q := q)
  apply Orbit.odd
  apply P.samples.hit (Orbit.odd_seed q) (P.measure.positive 0)
  by_cases hd : P.d = 0
  · have : IsEmpty (Fin P.d) := by rw [hd]; infer_instance
    simp
  have : NeZero P.d := ⟨hd⟩
  let c : Fin P.d → ℝ := fun i => P.period i * P.hecke i
  let h : ℝ := H q.A
  have hp : 0 < h := by unfold h H; positivity
  have ht : (∑ i, h^2 * (c i)^2) < ∑ _ : Fin P.d, (1:ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => normalized_term P z hm i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,mul_one] at ht
  have ha : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩
  have eh : (P.d : ℝ) ≤ h := by
    unfold h
    exact_mod_cast Nat.le_of_succ_le (P.measure.classes ha)
  have hs : h * (∑ i, (c i)^2) < 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← mul_assoc, ← sq,mul_one]
    exact ht.trans_le eh
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P.value c
  have e := b.trans (mul_le_mul_of_nonneg_right (P.measure.bessel ha) (by positivity))
  have e' : (∑ i, P.value i * c i)^2 < 1 := e.trans_lt hs
  change 0 < 1 + ∑ i, P.value i*c i
  nlinarith

theorem conditional_form (F : LFamily) (input : PeriodInput F) (z : GRH F)
    (m : ℕ) (ho : m%2 = 1) (hm : 10^40 ≤ m) : ByForm m := by
  obtain ⟨q⟩ := hasShape ho
  obtain ⟨P⟩ := input ho q
  exact hit P z hm

def N₀ : ℕ := threshold - 1

theorem theorem2_positive (F : LFamily) (input : PeriodInput F) (z : GRH F)
    (n : ℕ) (hn : N₀ < n) : ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i) := by
  unfold N₀ at hn
  exact seven_of_form (conditional_form F input z) n (by omega)

theorem theorem2 (F : LFamily) (input : PeriodInput F) (z : GRH F)
    (n : ℕ) (hn : N₀ < n) : ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) := by
  obtain ⟨f,_,h⟩ := theorem2_positive F input z n hn
  exact ⟨f,h⟩

end Pollock
