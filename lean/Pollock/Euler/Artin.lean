module

public import Pollock.Torus.Place
public import Pollock.Euler.Central
public import Pollock.Hecke

/-! Conductor comparison from the Artin formulas, with both
    representations evaluated on the same lower ramification groups.
    At positive depth the original parameter is trivial. -/
@[expose] public section
noncomputable section
namespace Pollock.Artin
open Finset Module Torus.Inertia

def fixed (W : Type) [AddCommGroup W] [Module ℂ W] (S : Finset ℂ) : Submodule ℂ W where
  carrier := {v | ∀ z ∈ S, z • v = v}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := by
    intro v w hv hw z hz
    rw [smul_add,hv z hz,hw z hz]
  smul_mem' := by
    intro a v hv z hz
    rw [smul_comm z a,hv z hz]

variable {S : Finset ℂ} (W : Type) [AddCommGroup W] [Module ℂ W]

theorem fixed_all (h : ∀ z ∈ S, z=1) : fixed W S = ⊤ := by
  rw [eq_top_iff]
  intro v _ z hz
  rw [h z hz,one_smul]

theorem fixed_none {z : ℂ} (hz : z ∈ S) (hne : z ≠ 1) : fixed W S = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have e : (z-1) • v = 0 := by rw [sub_smul,hv z hz,one_smul,sub_self]
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)

def loss (W : Type) [AddCommGroup W] [Module ℂ W] (S : Finset ℂ) : ℚ :=
  (finrank ℂ W:ℚ) - finrank ℂ (fixed W S)

theorem twice (S : Finset ℂ) : loss V S = 2*loss ℂ S := by
  unfold loss
  by_cases h : ∀ z ∈ S, z=1
  · rw [fixed_all V h,fixed_all ℂ h,finrank_top,finrank_top]
    ring
  push Not at h
  obtain ⟨z,hz,ne⟩ := h
  rw [fixed_none V hz ne,fixed_none ℂ hz ne,finrank_bot,finrank_bot,finrank_self,
    Module.finrank_pi,Fintype.card_fin]
  norm_num

/-- Input from local class field theory and the conductor formula.
    The tame term uses the inertia invariants killed by monodromy.
    The wild terms use the full two-dimensional space. -/
structure Ramified (a b : ℕ) where
  r : ℕ
  weight : Fin r → ℚ
  images : Fin r → Finset ℂ
  invariant : Submodule ℂ V
  action : ∀ v ∈ invariant, (-1:ℂ) • v = v
  character : (a:ℚ) = 1 + ∑ j, weight j * loss ℂ (images j)
  twist : (b:ℚ) = (2-(finrank ℂ invariant:ℚ)) + ∑ j, weight j * loss V (images j)

theorem exponent {a b : ℕ} (R : Ramified a b) : b = 2*a := by
  have e : R.invariant = ⊥ :=
    (Submodule.eq_bot_iff _).mpr (fun v h => wild_twist (R.action v h))
  have h : (b:ℚ) = 2*a := by
    rw [R.character,R.twist,e,finrank_bot,Nat.cast_zero,mul_add,mul_sum]
    simp only [twice,mul_left_comm (2:ℚ)]
    ring
  exact_mod_cast h

/-- The adjoint at a bad place has no positive-depth term. The
    inertia and monodromy conditions are given as a commutant in
    the trace-zero space. Its dimension is computed separately. -/
structure Data (D q qt qa : ℕ) where
  dpos : 0 < D
  tpos : 0 < qt
  apos : 0 < qa
  unramified : ∀ p, p.Prime → ¬ p ∣ D → ¬ p ∣ qt
  ramified : ∀ p, p.Prime → p ∣ D → Ramified (D.factorization p) (qt.factorization p)
  adj_good : ∀ p, p.Prime → ¬ p ∣ q → ¬ p ∣ qa
  adj_bad : ∀ p, p.Prime → p ∣ q → ∃ X, localMatrix X ∧
    qa.factorization p = 3 - finrank ℂ (central X)

variable {D q qt qa : ℕ} (R : Data D q qt qa)
include R

theorem twist_eq : qt = D^2 := by
  apply Nat.eq_of_factorization_eq R.tpos.ne' (pow_ne_zero _ R.dpos.ne')
  intro p
  by_cases pr : p.Prime
  · rw [Nat.factorization_pow,smul_apply,smul_eq_mul]
    by_cases hp : p ∣ D
    · exact exponent (R.ramified p pr hp)
    rw [Nat.factorization_eq_zero_of_not_dvd hp,
      Nat.factorization_eq_zero_of_not_dvd (R.unramified p pr hp),mul_zero]
  rw [Nat.factorization_eq_zero_of_not_prime _ pr,Nat.factorization_eq_zero_of_not_prime _ pr]

theorem adj_bad_exponent {p : ℕ} (pr : p.Prime) (hp : p ∣ q) :
    qa.factorization p = 2 := by
  obtain ⟨X,hX,e⟩ := R.adj_bad p pr hp
  rw [e,line_rank hX]

theorem adj_exact (hq : 0 < q) : qa = (∏ p ∈ q.primeFactors, p)^2 := by
  have np (p : ℕ) (hp : p ∈ q.primeFactors) : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  have nz : ∏ p ∈ q.primeFactors, p ≠ (0:ℕ) := Finset.prod_ne_zero_iff.mpr np
  apply Nat.eq_of_factorization_eq R.apos.ne' (pow_ne_zero _ nz)
  intro p
  by_cases hp : p ∈ q.primeFactors
  · have h := Nat.mem_primeFactors.mp hp
    rw [adj_bad_exponent R h.1 h.2.1,Nat.factorization_pow,smul_apply,smul_eq_mul,
      Nat.factorization_prod_apply np,Finset.sum_eq_single_of_mem p hp,h.1.factorization_self]
    intro j hj ne
    rw [(Nat.prime_of_mem_primeFactors hj).factorization,Finsupp.single_eq_of_ne ne.symm]
  by_cases pr : p.Prime
  · have hn : ¬ p ∣ q := fun a => hp (Nat.mem_primeFactors.mpr ⟨pr,a,hq.ne'⟩)
    have h : ¬p ∣ (∏ x ∈ q.primeFactors, x)^2 := fun h =>
      hn ((pr.dvd_of_dvd_pow h).trans (Nat.prod_primeFactors_dvd q))
    rw [Nat.factorization_eq_zero_of_not_dvd (R.adj_good p pr hn),
      Nat.factorization_eq_zero_of_not_dvd h]
  rw [Nat.factorization_eq_zero_of_not_prime _ pr,Nat.factorization_eq_zero_of_not_prime _ pr]

theorem adj_dvd (hq : 0 < q) : qa ∣ q^2 := by
  rw [adj_exact R hq]
  exact pow_dvd_pow_of_dvd (Nat.prod_primeFactors_dvd q) _

variable {A : ℕ} {c : ℕ → ℕ → ℝ}

theorem adj_place (P : Torus.Place A q c) (ha : A ∣ 3705) :
    qa = (2*P.oddLevel)^2 := by
  have hs : Squarefree (2*P.oddLevel) := Squarefree.squarefree_of_dvd
    (mul_dvd_mul_left 2 (P.level.trans ha)) (by decide +kernel)
  have e : q.primeFactors = (2*P.oddLevel).primeFactors := by
    rcases P.classify with ⟨_,eq,_⟩|⟨_,eq,_⟩
    · exact congrArg Nat.primeFactors eq
    refine (congrArg Nat.primeFactors eq).trans ?_
    rw [Nat.primeFactors_mul (by decide) P.pos.ne',
      Nat.primeFactors_mul (by decide) P.pos.ne',show 4 = 2^2 from rfl,
      Nat.primeFactors_pow _ (by decide)]
  rw [adj_exact R P.positive,e,Nat.prod_primeFactors_of_squarefree hs]

theorem adj_level (P : Torus.Place A q c) (ha : A ∣ 3705) :
    qa ∣ (2*A)^2 := by
  rw [adj_place R P ha]
  exact pow_dvd_pow_of_dvd (mul_dvd_mul_left 2 P.level) _

theorem adj_type (P : Torus.Place A q c) (ha : A ∣ 3705) :
    (P.τ = .steinberg ∧ qa = q^2) ∨ (P.τ = .tame ∧ 4*qa = q^2) := by
  rw [adj_place R P ha]
  rcases P.classify with ⟨t,eq,_⟩|⟨t,eq,_⟩
  · exact .inl ⟨t,congrArg (fun z : ℕ => z^2) eq.symm⟩
  exact .inr ⟨t,by nlinarith⟩

theorem half_log : L qt / 2 = L D := by
  rw [twist_eq R,Lpow]; norm_num

theorem adj_log (hq : 0 < q) : L qa / 2 ≤ L q := by
  have t := Lmono R.apos (Nat.le_of_dvd (pow_pos hq 2) (adj_dvd R hq))
  rw [Lpow] at t
  norm_num at t
  linarith

theorem local_exponent (p : ℕ) : qt.factorization p = 2 * D.factorization p := by
  rw [twist_eq R,Nat.factorization_pow,smul_apply,smul_eq_mul]

end Pollock.Artin
