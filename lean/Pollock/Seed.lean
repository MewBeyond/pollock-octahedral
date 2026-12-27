module

public import Pollock.Orbit
public import Pollock.Gram.Squares

/-! An integral starting vector for the rational torus. -/
@[expose] public section
namespace Pollock.Orbit
open Pollock.Lattice

theorem seed {N : ℕ} (h : N%4 = 1 ∨ N%4 = 2) : Seed N := by
  have a : ¬∃ i j : ℕ, N = 4^i*(8*j+7) := by
    rintro ⟨i,j,e⟩
    cases i with
    | zero => simp at e; omega
    | succ i => rw [pow_succ,mul_right_comm] at e; omega
  obtain ⟨x,y,z,e⟩ := (Gram.three_squares _).mpr a
  refine ⟨⟨x,y,z⟩,?_⟩
  simp only [sqn]
  exact_mod_cast e

theorem odd_seed {m : ℕ} (q : Shape m) : Seed (2*q.A*q.t) := by
  have a : q.A%2 = 1 := by
    have h : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩
    by_contra e
    have : 2 ∣ 3705 := dvd_trans (by omega : 2 ∣ q.A) h
    omega
  have t : q.t%2 = 1 := by
    by_contra e
    have hv : 2 ∣ q.t * q.s := dvd_mul_of_dvd_left (by omega : 2 ∣ q.t) _
    have h : 2 ∣ Nat.gcd (q.t*q.s) (2*q.A) :=
      Nat.dvd_gcd hv (dvd_mul_right _ _)
    rw [q.primeTo.gcd_eq_one] at h
    omega
  have x : q.A*q.t%2 = 1 := by rw [Nat.mul_mod,a,t]
  apply seed
  rw [mul_assoc]
  omega

theorem even_seed {b A t : ℕ}
    (h : (b = 1 ∧ A*t%4 = 1) ∨ (b = 2 ∧ A*t%2 = 1)) : Seed (b*A*t) := by
  apply seed
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [mul_assoc] <;> omega

end Pollock.Orbit
