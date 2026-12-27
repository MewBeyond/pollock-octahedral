module

public import Pollock.Spin.Restricted

/-! The genus and the proper spinor genus as orbits of local
    lattices in the same rational quadratic space. The latter uses
    one rational proper isometry and rotations of spinor norm one. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

local instance prime_place (p : Nat.Primes) : Fact (p:ℕ).Prime := ⟨p.property⟩

abbrev Family := (p : Nat.Primes) → Set (E ℚ_[(p:ℕ)])
abbrev Operators := (p : Nat.Primes) → A ℚ_[(p:ℕ)]

def Genus (L : Family) :=
  (∃ S : Finset Nat.Primes, ∀ p, p ∉ S → L p = lat (p:ℕ)) ∧
  ∀ p : Nat.Primes, ∃ M : A ℚ_[(p:ℕ)], Mᵀ * M = 1 ∧ moved M (lat p) = L p

def SpinorGenus (L : Family) :=
  ∃ (R : A ℚ) (T : Operators), Proper R ∧
    (∃ S : Finset Nat.Primes, ∀ p, p ∉ S → moved (T p) (lat p) = lat p) ∧
    ∀ p, DiagNorm (T p) 1 ∧ moved (baseChange R p * T p) (lat p) = L p

variable {L : Family}

theorem SpinorGenus.genus (h : SpinorGenus L) : Genus L := by
  obtain ⟨R,T,g,⟨S,hs⟩,ht⟩ := h
  obtain ⟨a,u⟩ := g.exists_norm
  constructor
  · refine ⟨S ∪ bad R,fun p hp => ?_⟩
    rw [← (ht p).2,moved_mul,hs p (fun e => hp (Finset.mem_union_left _ e))]
    exact ordinary R g p (fun e => hp (Finset.mem_union_right _ e))
  intro p
  have t := (diagonal_iff.mp (ht p).1).proper
  have q := (u.map (Rat.castHom ℚ_[(p:ℕ)])).proper
  exact ⟨_,(q.mul t).1,(ht p).2⟩

theorem transport {p : ℕ} [Fact p.Prime] {B M : A ℚ_[p]} {a v : ℚ_[p]}
    (b : SpinNorm B a) (m : SpinNorm M v) (h : inLocalNorm p (v/a)) :
    ∃ T, DiagNorm T 1 ∧ moved (B*T) (lat p) = moved M (lat p) := by
  obtain ⟨Y,y,e⟩ := gets_unit h
  have u := (b.inverse.mul m).mul y.inverse
  have t : a⁻¹*v*(v/a)⁻¹ = 1 := by
    rw [mul_comm a⁻¹,← div_eq_mul_inv v a,mul_inv_cancel₀ y.lift.1]
  rw [t] at u
  refine ⟨_,diagonal_iff.mpr u,?_⟩
  rw [← mul_assoc,← mul_assoc,b.proper.right,one_mul,moved_mul,y.proper.stable_inverse e]

theorem at_place (h : Genus L) (p : Nat.Primes) :
    ∃ M : A ℚ_[(p:ℕ)], ∃ v, SpinNorm M v ∧ moved M (lat p) = L p ∧
      (L p = lat p → v = 1) := by
  by_cases e : L p = lat p
  · exact ⟨_,_,norm_one,(moved_one _).trans e.symm,fun _ => rfl⟩
  obtain ⟨B,b,f⟩ := h.2 p
  obtain ⟨C,c,g⟩ := orient b (S := lat p) (fun _ => neg_mem)
  obtain ⟨w,hw⟩ := c.exists_norm
  exact ⟨C,w,hw,g.trans f,fun u => (e u).elim⟩

theorem Genus.spinor (h : Genus L) : SpinorGenus L := by
  classical
  obtain ⟨S,hs⟩ := h.1
  choose M v hv ht he using at_place h
  have hz (p : Nat.Primes) : v p ≠ 0 := (hv p).lift.1
  have hp (p : Nat.Primes) (g : p ∉ S) : (v p).valuation = 0 := by
    rw [he p (hs p g)]
    simp
  obtain ⟨a,w,pos,u⟩ := spinor_factorization v hz S hp
  let R := rot (pack a w)
  have r : SpinNorm R (nrd a w) := by
    apply lift_iff.mpr
    exact ⟨pos.ne',_,pack_norm a w,rfl⟩
  have comp (p : Nat.Primes) : SpinNorm (baseChange R p) (↑(nrd a w):ℚ_[(p:ℕ)]) :=
    r.map (Rat.castHom ℚ_[(p:ℕ)])
  choose T d e using fun p => transport (comp p) (hv p) (u p)
  refine ⟨R,T,r.proper,⟨S ∪ bad R,?_⟩,fun p => ⟨d p,(e p).trans (ht p)⟩⟩
  intro p g
  have hp₁ := hs p (fun j => g (Finset.mem_union_left _ j))
  have hp₂ := ordinary R r.proper p (fun j => g (Finset.mem_union_right _ j))
  have eq := (e p).trans ((ht p).trans hp₁)
  have t := congrArg (moved (baseChange R p)ᵀ) eq
  rw [← moved_mul,← mul_assoc,(comp p).proper.1,one_mul,
    (comp p).proper.stable_inverse hp₂] at t
  exact t

theorem genus_iff_spinor (L : Family) : Genus L ↔ SpinorGenus L :=
  ⟨Genus.spinor,SpinorGenus.genus⟩

end Pollock.Spin
