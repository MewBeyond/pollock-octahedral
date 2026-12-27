module

public import Pollock.Joint
public import Pollock.Torus.Arch

/-! Local-to-global product in the toric period identity. -/
@[expose] public section
noncomputable section
namespace Pollock

def localAdjoint (τ : DyadicType) := (1-τ.adjRoot/2)⁻¹

def localBaseChange (τ : DyadicType) := (1-τ.stdRoot/Real.sqrt 2)⁻¹

theorem local_values (τ : DyadicType) :
    (localBaseChange τ,localAdjoint τ) =
    match τ with
    | .steinberg => (2,4/3)
    | .tame => (1,2/3) := by
  cases τ
  · have h : 1 / Real.sqrt 2 / Real.sqrt 2 = (1:ℝ) / 2 := by
      rw [div_div,← sq,Real.sq_sqrt (by norm_num)]
    rw [localBaseChange, DyadicType.stdRoot,h]
    norm_num [localAdjoint,DyadicType.adjRoot]
  · norm_num [localBaseChange,localAdjoint,DyadicType.stdRoot,DyadicType.adjRoot]

/-- Multiplier remaining after extracting the discriminant at two. -/
def localTwo (τ : DyadicType) : ℝ :=
  2*(1-(1/2:ℝ)^2)*localAdjoint τ / localBaseChange τ

theorem dyadicFactor (τ : DyadicType) : localTwo τ = 1 := by
  have h := local_values τ
  cases τ <;> norm_num only [Prod.mk.injEq] at h <;>
    norm_num [localTwo,h.1,h.2]

namespace Torus

open Finset

def part (D p : ℕ) : ℝ := (Real.sqrt ((p:ℝ)^D.factorization p))⁻¹

variable {A D q : ℕ}

def beta (B : Chandee.LocalData A D q) (τ : DyadicType) (p : ℕ) :=
  part D p * (if p = 2 then localTwo τ else 1) * (if p ∈ removed A then B.b p else 1)

theorem product_parts (hD : 0 < D) :
    ∏ p ∈ D.primeFactors, part D p = (Real.sqrt D)⁻¹ := by
  have h : (D:ℝ) = ∏ p ∈ D.primeFactors, (p:ℝ)^D.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hD.ne'
  unfold part
  rw [prod_inv_distrib, ← Real.sqrt_prod D.primeFactors (by intros; positivity)]
  rw [← h]

theorem odd_support (hD : 0 < D) (hd : A ∣ D) : removed A ⊆ D.primeFactors := by
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨(Chandee.four_primes hp).2.1,
    ((mem_filter.mp hp).2.trans hd),hD.ne'⟩

theorem exp_bad (B : Chandee.LocalData A D q) :
    Real.exp (Chandee.badLog B) = ∏ p ∈ removed A, B.b p := by
  rw [Chandee.badLog,Real.exp_sum]
  exact prod_congr rfl fun p hp => Real.exp_log
    ((B.localFactor p hp).positive (Chandee.four_primes hp).2.1.one_lt)

theorem assembled (B : Chandee.LocalData A D q) (τ : DyadicType)
    (hD : 0 < D) (hd : 2*A ∣ D) :
    ∏ p ∈ D.primeFactors, beta B τ p =
      (localTwo τ*Real.exp (Chandee.badLog B))/Real.sqrt D := by
  have sub := odd_support hD ((dvd_mul_left A 2).trans hd)
  have h : 2 ∈ D.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(dvd_mul_right 2 A).trans hd,hD.ne'⟩
  simp only [beta,prod_mul_distrib,product_parts hD,prod_ite_eq',ite_eq_left h,
    prod_ite_mem,inter_eq_right.mpr sub,exp_bad]
  ring

/-- The completed formula after the finite-place calculations, with
    the torus and ambient Haar volumes included on the left. -/
def Identity (B : Chandee.LocalData A D q) (τ : DyadicType)
    (P base adj eta : ℝ) : Prop :=
  ((2*(etaArch*eta))*P)^2/2 =
    rhs base adj (∏ p ∈ D.primeFactors, beta B τ p)

theorem reduce {B : Chandee.LocalData A D q} {τ : DyadicType}
    {P base adj eta : ℝ} (hc : 0 < adj) (hD : 0 < D) (hd : 2*A ∣ D)
    (h : Identity B τ P base adj eta) :
    ((2*eta/Real.pi)*P)^2/2 =
      (Real.pi^2/6)/Real.pi * base/adj *
        (localTwo τ*Real.exp (Chandee.badLog B))/Real.sqrt D := by
  rw [Identity,eta_arch,reduce_arch _ _ _ hc,assembled _ _ hD hd,
    show 2*(1/Real.pi*eta) = 2*eta/Real.pi by ring,← mul_div_assoc] at h
  exact h

theorem shape_odd {m : ℕ} (x : Shape m) : ¬ 2 ∣ x.A*x.t := by
  rw [Nat.prime_two.dvd_mul]
  have a : x.A ∣ 3705 := ⟨x.g,by rw [mul_comm,x.level]⟩
  have b := x.primeTo.of_dvd_left (dvd_mul_right x.t x.s)
  have c := (b.of_dvd_right (dvd_mul_right 2 x.A)).symm
  exact fun d => d.elim (fun r => (by decide : ¬ 2 ∣ 3705) (r.trans a))
    (Nat.prime_two.coprime_iff_not_dvd.mp c)

theorem at_two {m : ℕ} (x : Shape m) (k : ℕ) :
    part (2^k*x.A*x.t) 2 = (Real.sqrt ((2:ℝ)^k))⁻¹ := by
  have h := x.ap
  have t := x.tp
  rw [part, mul_assoc, Nat.factorization_mul (by positivity) (by positivity),
    add_apply,Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd (shape_odd x)]
  simp

end Torus
end Pollock
