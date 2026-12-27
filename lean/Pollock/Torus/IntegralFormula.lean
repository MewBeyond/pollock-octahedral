module

public import Pollock.Torus.Unmarked
public import Pollock.Torus.Unramified

/-! Evaluate the integrals at every finite place and prove the support
    of the product in the completed global period formula. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.CST
open Orbit Orbit.Alignment Pollock.Lattice MeasureTheory Finset

variable {p m A D q N : ℕ} [Fact p.Prime]

def product (f : ℕ → ℝ) := ∏' p : ℕ, if p.Prime then f p else 1

/-- The identity before evaluating the local integrals. At unramified
    places a unit representative or diagonal coordinates are used. -/
structure Formula (C : Catalogue m) (N : ℕ) (B : Chandee.LocalData A D q)
    (P base adj eta : ℝ) where
  factor : ℕ → ℝ
  global_eq : ((2*(etaArch*eta))*P)^2/2 =
    rhs base adj (product factor)
  unramified (p : ℕ) [Fact p.Prime] : ¬p ∣ D → Outside B p (factor p)
  ramified (p : ℕ) [Fact p.Prime] : p ∈ D.primeFactors →
    ∀ y : V ℤ_[p], Local m y → sqn y = N →
      (align (initial N) m).run p (raiseV y) = over (initial N) →
      ∃ T : Test C D y, factor p = Factors.raw B p T.integral ∧
        (p ≠ 2 → p ∉ removed A → Nonempty (Unmarked T (B.c p 1)))

variable {C : Catalogue m} {B : Chandee.LocalData A D q} {P base adj eta : ℝ}

theorem Formula.finite (F : Formula C N B P base adj eta) :
    product F.factor = ∏ p ∈ D.primeFactors, F.factor p := by
  have hd : D ≠ 0 := by rw [← B.disc]; have := B.pos; positivity
  let f := fun p : ℕ => if p.Prime then F.factor p else 1
  have h : HasProd f (∏ p ∈ D.primeFactors, f p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    unfold f
    split
    · rename_i pr
      let _ : Fact p.Prime := ⟨pr⟩
      have u : ¬p ∣ D := fun e => hp (Nat.mem_primeFactors.mpr ⟨pr,e,hd⟩)
      exact (F.unramified p u).evaluate u
    rfl
  exact h.tprod_eq.trans (prod_congr rfl fun _ hp =>
    ite_eq_left (Nat.mem_primeFactors.mp hp).1)

theorem evaluate (F : Formula C N B P base adj eta)
    (hm : m ∣ 7410) (hd : m ∣ N) (hn : 0 < N) (hN : Squarefree N)
    (ha : A ∣ m) (h : Seed N) (disc : D = 4*N) : Identity B B.twoData.τ P base adj eta := by
  rw [Identity,F.global_eq,F.finite]
  apply congrArg (rhs base adj)
  apply prod_congr rfl
  intro p hp
  let _ : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  obtain ⟨y,hy,yn,e⟩ := Centralizer.matched hm hd hn (initial_norm h) p
  obtain ⟨T,t,r⟩ := F.ramified p hp y hy yn e
  by_cases u : p=2 ∨ p ∈ removed A
  · have sel : p=2 ∨ p ∣ m := u.imp_right (fun k => ((mem_filter.mp k).2).trans ha)
    rw [t,T.evaluate hd hN sel hy yn,Factors.multiplier B u]
  push Not at u
  obtain ⟨S⟩ := r u.1 u.2
  have pr := (Fact.out : p.Prime)
  have hc := Nat.dvd_of_mem_primeFactors hp
  have odd : 2 < p := lt_of_le_of_ne pr.two_le (Ne.symm u.1)
  have dv : p ∣ N := by
    rw [disc] at hc
    apply (pr.dvd_mul.mp hc).resolve_left
    intro h4
    exact u.1 (((Nat.dvd_prime Nat.prime_two).mp
      (pr.dvd_of_dvd_pow (n := 2) (by exact h4))).resolve_left pr.ne_one)
  have hu := (abs_le.mp ((B.spherical odd pr u.2).traces (by decide : 0 < 1)).1).1
  rw [t,S.evaluate dv hN yn hu,Factors.spherical B odd hc u.2,beta,
    ite_eq_right u.1,ite_eq_right u.2,mul_one,mul_one]

end Pollock.Torus.CST
