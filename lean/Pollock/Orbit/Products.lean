module

public import Pollock.Orbit.Unique

/-! Products of the full local sets of cosets. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Finset

abbrev Translations (s : ℕ) :=
  (p : ↥s.primeFactors) → Index (p.val^s.factorization p.val)

namespace Translations
variable {s p : ℕ}

theorem prime_count (hp : p.Prime) (e : ℕ) :
    Fintype.card (Index (p^e)) = geom p e := by
  rw [Index.count,Nat.divisors_prime_pow hp,sum_map,Index.geom_eq]
  rfl

theorem count (s : ℕ) :
    Fintype.card (Translations s) = ∏ p ∈ s.primeFactors, geom p (s.factorization p) := by
  unfold Translations
  rw [Fintype.card_pi,← prod_coe_sort s.primeFactors (fun p => geom p (s.factorization p))]
  apply prod_congr rfl
  intro p _
  exact prime_count (Nat.mem_primeFactors.mp p.property).1 _

theorem sum_divisors (hs : 0 < s) :
    Fintype.card (Translations s) = ∑ a ∈ s.divisors, a := by
  rw [count,← Index.decomposition hs,Index.count]

theorem card_pos (s : ℕ) : 0 < Fintype.card (Translations s) := by
  rw [count]
  exact prod_pos fun p _ => geom_pos _ _

variable [Fact p.Prime]

def atPrime (i : Translations s) (hs : 0 < s) (hp : p ∣ s) :
    Index (p^s.factorization p) :=
  i ⟨p,Nat.mem_primeFactors.mpr ⟨Fact.out,hp,hs.ne'⟩⟩

theorem odd_prime (ho : s%2=1) (hp : p ∣ s) : p%2 = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with h|h
  · rw [h] at hp
    omega
  exact h

def split (ho : s%2=1) (hp : p ∣ s) : Split.Data ℤ_[p] :=
  Classical.choice (Split.exists_at (odd_prime ho hp))

def scalar (i : Translations s) (hs : 0 < s) (ho : s%2=1) (hp : p ∣ s) : ℤ_[p] :=
  (split ho hp).scalar ((atPrime i hs hp).matrix ℤ_[p])

def vector (i : Translations s) (hs : 0 < s) (ho : s%2=1) (hp : p ∣ s) : V ℤ_[p] :=
  (split ho hp).vector ((atPrime i hs hp).matrix ℤ_[p])

theorem norm (i : Translations s) (hs : 0 < s) (ho : s%2=1) (hp : p ∣ s) :
    nrd (scalar i hs ho hp) (vector i hs ho hp) = (p:ℤ_[p])^s.factorization p := by
  rw [scalar,vector,Index.norm,Nat.cast_pow]

theorem divides (i : Translations s) (hs : 0 < s) (ho : s%2=1) (hp : p ∣ s) :
    nrd (scalar i hs ho hp) (vector i hs ho hp) ∣ (s:ℤ_[p]) := by
  rw [norm,← Nat.cast_pow]
  exact_mod_cast map_dvd (Nat.castRingHom ℤ_[p]) (Nat.ordProj_dvd s p)

end Translations
end Pollock.Orbit
