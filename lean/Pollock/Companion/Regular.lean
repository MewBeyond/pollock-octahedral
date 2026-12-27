module

public import Pollock.Companion.Lifting

/-! Passing from local tests at 2, 3 and 5 to the regularity hypothesis. -/
@[expose] public section
namespace Pollock.Companion
open Polynomial

def Regular (g : Triple) : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p : ℕ, ∀ [Fact p.Prime], Represents g 1 n ℤ_[p]) →
    Represents g 1 n ℤ

def Supported (g : Triple) : Prop := g.a*g.b*g.c ∣ 30^20

variable {p : ℕ} [Fact p.Prime]

theorem ternary_lift (hp : p%2 = 1) (a b c u : ℤ_[p])
    (ha : PadicInt.toZMod a ≠ 0) (hb : PadicInt.toZMod b ≠ 0)
    (hc : PadicInt.toZMod c ≠ 0) :
    ∃ x y z : ℤ_[p], a*x^2+b*y^2+c*z^2 = u := by
  let m := PadicInt.toZMod (u-c)
  have odd : Fintype.card (ZMod p) % 2 = 1 := by rw [ZMod.card];exact hp
  have h2 : (C (PadicInt.toZMod b)*X^2-C m).degree = 2 := by
    rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 hb];norm_num),degree_C_mul_X_pow 2 hb]
    norm_num
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_C_mul_X_pow 2 ha) h2 odd
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,m,map_sub] at h
  let v : ℤ_[p] := x.val
  let w : ℤ_[p] := y.val
  have red : PadicInt.toZMod c * 1^2 = PadicInt.toZMod (u-(a*v^2+b*w^2)) := by
    simp only [v,w,one_pow,mul_one,map_sub,map_add,map_mul,map_pow,map_natCast,
      ZMod.natCast_zmod_val]
    linear_combination h
  obtain ⟨z,hz⟩ := Lattice.lift_sq hp c _ hc 1 one_ne_zero red
  exact ⟨v,w,z,by rw [hz,add_sub_cancel]⟩

theorem outside {g : Triple} {h : ℕ} (n : ℕ) (hg : Supported g)
    (hh : h ∣ 62208) (hp : 5 < p) : Represents g h n ℤ_[p] := by
  have pr : Nat.Prime p := Fact.out
  have hn : ¬p ∣ 30 := by
    rw [show 30 = 2*3*5 by decide,pr.dvd_mul,pr.dvd_mul]
    simp only [Nat.prime_dvd_prime_iff_eq pr Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq pr Nat.prime_three,Nat.prime_dvd_prime_iff_eq pr Nat.prime_five]
    omega
  have co : ¬p ∣ h*g.a*g.b*g.c := by
    rw [mul_assoc,mul_assoc]
    intro hz
    rcases pr.dvd_mul.mp hz with e|e
    · exact hn (pr.dvd_of_dvd_pow (e.trans (hh.trans (by decide : 62208 ∣ 30^8))))
    · exact hn (pr.dvd_of_dvd_pow (e.trans (show g.a*(g.b*g.c) ∣ 30^20 by
        rw [← mul_assoc];exact hg)))
  simp only [pr.dvd_mul] at co
  have good (t : ℕ) (ht : ¬p ∣ t) : PadicInt.toZMod ((h:ℤ_[p])*(t:ℤ_[p])) ≠ 0 := by
    rw [← Nat.cast_mul,map_natCast]
    exact fun e => (pr.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ p).mp e)).elim
      (fun v => co (Or.inl (Or.inl (Or.inl v)))) ht
  obtain ⟨x,y,z,hx⟩ := ternary_lift (pr.eq_two_or_odd.resolve_left (by omega))
    _ _ _ (n:ℤ_[p]) (good g.a (by tauto)) (good g.b (by tauto)) (good g.c (by tauto))
  refine ⟨x,y,z,?_⟩
  unfold Triple.F
  linear_combination hx

theorem cancel_scale {g : Triple} {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (reg : Regular g) (all : ∀ p : ℕ, ∀ [Fact p.Prime], Represents g h n ℤ_[p]) :
    Represents g h n ℕ := by
  have dv : (h:ℤ) ∣ n := by
    apply Orbit.from_all
    intro p _
    obtain ⟨x,y,z,e⟩ := all p
    push_cast
    exact ⟨g.F x y z,e.symm⟩
  obtain ⟨k,e⟩ := Int.natCast_dvd_natCast.mp dv
  have pos : 0 < k := Nat.pos_of_ne_zero (by intro t;rw [t,mul_zero] at e;omega)
  have loc (p : ℕ) [Fact p.Prime] : Represents g 1 k ℤ_[p] := by
    obtain ⟨x,y,z,ex⟩ := all p
    rw [e,Nat.cast_mul] at ex
    exact ⟨x,y,z,by rw [Nat.cast_one,one_mul];exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hh.ne') ex⟩
  obtain ⟨x,y,z,hx⟩ := reg k pos loc
  rw [Nat.cast_one,one_mul] at hx
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  rw [e]
  simp only [Nat.cast_id]
  apply congrArg (h * ·)
  apply Int.ofNat_inj.mp
  unfold Triple.F at *
  push_cast
  simpa only [sq_abs] using hx

theorem test_regular {g : Triple} {h n : ℕ} (hg : Supported g)
    (hh : h ∣ 62208) (hn : 0 < n) (reg : Regular g)
    (t2 : Test g h n 2 8) (t3 : Test g h n 3 5) (t5 : Test g h n 5 1) :
    Represents g h n ℕ := by
  refine cancel_scale (Nat.pos_of_dvd_of_pos hh (by decide)) hn reg ?_
  intro p _
  have e : p = 2 ∨ p = 3 ∨ p = 5 ∨ 5 < p := by
    have h : Nat.Prime p := Fact.out
    have p2 := h.two_le
    have p4 : p ≠ 4 := by intro t;rw [t] at h;exact (by decide : ¬Nat.Prime 4) h
    omega
  rcases e with rfl|rfl|rfl|e
  · exact from_test hn t2
  · exact from_test hn t3
  · exact from_test hn t5
  · exact outside n hg hh e

end Pollock.Companion
