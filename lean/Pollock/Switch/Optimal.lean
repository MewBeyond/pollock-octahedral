module

public import Pollock.Switch.Criterion

/-! The least uniform multiplier for a single congruence. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
/-- All the forms with first coefficient one represent the class 1 mod 120. -/
theorem principal (b c n : ℕ) (h : (1,b,c) ∈ triples) (r : n ≡ 1 [MOD 120]) :
    ∃ x y z : ℕ, n = 1*x^2+b*y^2+c*z^2 := by
  apply (single 1 b c h n).mp
  refine ⟨n,0,0,?_⟩
  simpa [sq] using r.mul_right' n

def Uniform (C : ℕ) : Prop := ∀ a b c : ℕ, (a,b,c) ∈ triples → ∀ n : ℕ, 0 < n →
  (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD C*n]) → ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2

theorem Uniform.obstruction {C : ℕ} (u : Uniform C) (b n : ℕ)
    (h : (1,b,b) ∈ triples) (pos : 0 < n)
    (miss : ∀ x y z : ℕ, n ≠ 1*x^2+b*y^2+b*z^2)
    (t : ℕ) (r : n*(1+C*t) ≡ 1 [MOD 120]) : False := by
  obtain ⟨x,y,z,eq⟩ := principal b b _ h r
  have e : n*(1+C*t) ≡ n [MOD C*n] := by
    rw [show n*(1+C*t) = C*n*t+n by ring]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (C*n) t)).add_right n |>.trans
      (by rw [zero_add])
  rw [eq] at e
  obtain ⟨i,j,k,hk⟩ := u _ _ _ h _ pos ⟨x,y,z,e⟩
  exact miss i j k hk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem residue_choices : ∀ r : Fin 120, r.val ≠ 0 → ∃ t : Fin 120,
    61*(1+r.val*t.val) % 120 = 1 ∨ 41*(1+r.val*t.val) % 120 = 1 ∨
    97*(1+r.val*t.val) % 120 = 1 := by decide +kernel

/-- Among moduli C*n, exactly the multiples of 120 work for all 95 forms. -/
theorem optimal (C : ℕ) : Uniform C ↔ 120 ∣ C := by
  constructor
  · intro u
    by_contra fail
    let r : Fin 120 := ⟨C%120, Nat.mod_lt _ (by decide)⟩
    have nz : r.val ≠ 0 := fun e => fail (Nat.dvd_of_mod_eq_zero e)
    obtain ⟨t,d⟩ := residue_choices r nz
    have lift (n : ℕ) (e : n*(1+r.val*t.val) % 120 = 1) :
        n*(1+C*t.val) ≡ 1 [MOD 120] := by
      have cr : C ≡ r.val [MOD 120] := (Nat.mod_modEq _ _).symm
      exact (((cr.mul_right t.val).add_left 1).mul_left n).trans e
    rcases d with h|h|h
    · refine u.obstruction 8 61 (by decide +kernel) (by decide) ?_ t.val (lift _ h)
      intro x y z e
      have eq := congrArg (Nat.cast : ℕ → ℤ) e
      push_cast at eq
      have := sq8 (x:ℤ)
      omega
    · refine u.obstruction 3 41 (by decide +kernel) (by decide) ?_ t.val (lift _ h)
      intro x y z e
      have eq := congrArg (Nat.cast : ℕ → ℤ) e
      push_cast at eq
      have := sq3 (x:ℤ)
      omega
    · refine u.obstruction 5 97 (by decide +kernel) (by decide) ?_ t.val (lift _ h)
      intro x y z e
      have eq := congrArg (Nat.cast : ℕ → ℤ) e
      push_cast at eq
      have := sq5 (x:ℤ)
      omega
  intro d a b c h n _ loc
  obtain ⟨x,y,z,e⟩ := loc
  exact (single a b c h n).mp ⟨x,y,z,e.of_dvd (mul_dvd_mul_right d n)⟩

end Pollock.Switch
