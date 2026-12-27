module

public import Pollock.Switch.Nonresidue

/-! The auxiliary prime and the two residue progressions. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

def Target (L : ℤ) (p : ℕ) : Prop :=
  (L=1 ∨ L=2) ∧ p%8=7 ∨ L=3 ∧ p%12=5

variable {L : ℤ} {n p : ℕ}

theorem Target.bounds (h : Target L p) : 1 ≤ L ∧ L ≤ 3 ∧ Odd p := by
  rw [Nat.odd_iff]
  unfold Target at h
  omega

theorem Target.sign (h : Target L p) : jacobiSym (-L) p = -1 := by
  rw [jacobiSym.mod_right (-L) h.bounds.2.2]
  rcases h with ⟨rfl|rfl,r⟩|⟨rfl,r⟩
  · rw [show p%(4*Int.natAbs (-1))=3 by norm_num;omega]
    decide +kernel
  · rw [show p%(4*Int.natAbs (-2))=7 by norm_num;omega]
    decide +kernel
  · rw [show p%(4*Int.natAbs (-3))=5 by norm_num;omega]
    decide +kernel

theorem choose_prime (v : ((L=1 ∨ L=2) ∧ n%8=1) ∨ (L=3 ∧ n%4=1 ∧ n%3=1))
    (ns : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ 3*n+7 < p ∧ Target L p ∧
      ∃ u : ZMod p, u^2 = (-L : ℤ)*(n : ZMod p) := by
  have hn : Odd n := Nat.odd_iff.mpr (by omega)
  have ex : ∃ p : ℕ, p.Prime ∧ 3*n+7 < p ∧ Target L p ∧ jacobiSym p n = -1 := by
    rcases v with ⟨w,_⟩|⟨w,_,h⟩
    · obtain ⟨p,a,b,c,d⟩ := progress hn ns (odd_cop hn) (by decide) (r:=7) (by decide) (3*n+7)
      exact ⟨p,a,b,Or.inl ⟨w,c⟩,d⟩
    · have co : n.Coprime 12 := by
        have co₂ := Nat.coprime_two_left.mpr hn
        have co₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ n by omega)
        exact ((co₂.pow_left 2).mul_left co₃).symm
      obtain ⟨p,a,b,c,d⟩ := progress hn ns co (by decide) (r:=5) (by decide) (3*n+7)
      exact ⟨p,a,b,Or.inr ⟨w,c⟩,d⟩
  obtain ⟨p,pr,b,r,j⟩ := ex
  let : Fact p.Prime := ⟨pr⟩
  have s : jacobiSym (-L*n) p = 1 := by
    rw [jacobiSym.mul_left,r.sign,
      jacobiSym.quadratic_reciprocity_one_mod_four (by omega) r.bounds.2.2,j]
    decide
  obtain ⟨u,a⟩ := ZMod.isSquare_of_jacobiSym_eq_one s
  refine ⟨p,pr,b,r,u,?_⟩
  push_cast at a ⊢
  exact (sq u).trans a.symm

end Pollock.Switch
