module

public import Pollock.Even.Packet

/-! Explicit local conductor exponents, for both discriminants at two
    and for every odd prime in their support. -/
@[expose] public section
noncomputable section
namespace Pollock
namespace Artin
variable {D q qt qa : ℕ}

theorem order_at_two (n k : ℕ) (h : 2^k ∣ n) (h' : ¬ 2^(k+1) ∣ n) :
    n.factorization 2 = k := by
  have e : n ≠ 0 := fun t => h' (by rw [t]; exact dvd_zero _)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization e] at h h'
  omega

theorem odd_prime (R : Artin.Data D q qt qa) {p d : ℕ} (pr : p.Prime)
    (hp : 2 < p) (hd : 4*d = D) (sf : Squarefree d) (hm : p ∣ D) :
    qt.factorization p = 2 := by
  have a : ¬ p ∣ 4 := fun h =>
    (show p ≠ 2 by omega) (((Nat.dvd_prime Nat.prime_two).mp
      (pr.dvd_of_dvd_pow (n := 2) h)).resolve_left pr.ne_one)
  have e : p ∣ d := (pr.dvd_mul.mp (hd.symm ▸ hm)).resolve_left a
  rw [local_exponent R,← hd,Nat.factorization_mul (by decide) sf.ne_zero,add_apply,
    Nat.factorization_eq_zero_of_not_dvd a, Nat.factorization_eq_one_of_squarefree sf pr e]
  decide

end Artin

variable {F : LFamily} {m b : ℕ} {q : Shape m}

theorem Packet.exponents (P : Packet F q) (i : Fin P.d) :
    (P.data i).qt.factorization 2 = 6 ∧
    ∀ p, p.Prime → 2 < p → p ∣ Delta q → (P.data i).qt.factorization p = 2 := by
  have e := Kronecker.dyadic_level q
  rw [show (Kronecker.oddField q).conductor = Delta q from Kronecker.oddField_primitive q] at e
  constructor
  · rw [Artin.local_exponent (P.data i).artin,Artin.order_at_two (Delta q) 3 e.1 e.2]
  intro p pr hp
  exact Artin.odd_prime (P.data i).artin pr hp (by unfold Delta;ring)
    (Kronecker.twice q).1

namespace Even

theorem Family.exponents [NeZero b] (P : Family F b q) (hc : choice b m) (i : Fin P.d) :
    (P.data i).qt.factorization 2 = 2*b+2 ∧
    ∀ p, p.Prime → 2 < p → p ∣ disc b q → (P.data i).qt.factorization p = 2 := by
  have e := dyadic_level q hc
  rw [show (fieldChar b q).conductor = disc b q from primitive q hc] at e
  have sf : Squarefree (b*q.A*q.t) := by
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
    · simpa using (Kronecker.radical q).1
    exact (Kronecker.twice q).1
  constructor
  · rw [Artin.local_exponent (P.data i).artin]
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [Artin.order_at_two (disc 1 q) 2 e.1 e.2]
    rw [Artin.order_at_two (disc 2 q) 3 e.1 e.2]
  intro p pr hp
  exact Artin.odd_prime (P.data i).artin pr hp (by unfold disc;ring) sf

end Even
end Pollock
