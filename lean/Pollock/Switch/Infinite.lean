module

public import Pollock.Switch.Divide

/-! Two opposite rotations force unbounded divisibility in the absence of a target representation. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

def AllDiv (n : ℤ) (k : ℕ) : Prop :=
  ∀ x y z : ℤ, x^2+4*y^2+4*z^2=n → 3^k ∣ x

variable {x y z n : ℤ} {k : ℕ}

theorem rotate_three (h : AllDiv n k) (e : x^2+4*y^2+4*z^2=n)
    (hx : 3 ∣ x) (s : 3 ∣ y-z) : 3^(k+1) ∣ x+4*y-4*z := by
  obtain ⟨a,ha⟩ := (show 3 ∣ x+4*y-4*z by omega)
  obtain ⟨b,hb⟩ := (show 3 ∣ x+y+2*z by omega)
  obtain ⟨c,hc⟩ := (show 3 ∣ x-2*y-z by omega)
  have q : (3*a)^2+4*(3*b)^2+4*(3*c)^2=9*n := by
    rw [← ha,← hb,← hc]
    linear_combination 9*e
  rw [ha,pow_succ']
  exact mul_dvd_mul_left 3 (h a b c (by linarith))

theorem divisibility (r : ¬ 3 ∣ n) (ns : ¬ ∃ v, (D 4 36).q v=n) (j : ℕ) : AllDiv n j := by
  induction j with
  | zero =>
    intro x y z _
    rw [pow_zero]
    exact one_dvd _
  | succ i ih =>
    intro x y z e
    have a : ¬ 3 ∣ y := by
      rintro ⟨t,rfl⟩
      exact ns (repD x z t (by linarith))
    have b : ¬ 3 ∣ z := by
      rintro ⟨t,rfl⟩
      exact ns (repD x y t (by linarith))
    have hx : 3 ∣ x := by
      have f := sq3 x
      have g := sq3 y
      have l := sq3 z
      omega
    have ex : ∃ w : ℤ, w^2=z^2 ∧ 3 ∣ y-w := by
      by_cases d : 3 ∣ y-z
      · exact ⟨z,rfl,d⟩
      refine ⟨-z,by ring,?_⟩
      rcases (show y%3=1 ∨ y%3=2 by omega) with f|f <;>
        rcases (show z%3=1 ∨ z%3=2 by omega) with g|g <;> omega
    obtain ⟨w,hw,d⟩ := ex
    rw [← hw] at e
    have f := rotate_three ih e hx d
    have g := rotate_three ih (x:=x) (y:=w) (z:=y) (by linarith) hx (by omega)
    have u : IsCoprime (3:ℤ) 2 := by rw [Int.isCoprime_iff_gcd_eq_one];decide
    apply u.pow_left.dvd_of_dvd_mul_left
    rw [show 2*x=(x+4*y-4*w)+(x+4*w-4*y) by ring]
    exact dvd_add f g

theorem unbounded (h : ∀ i : ℕ, (3:ℤ)^i ∣ x) : x=0 := by
  by_contra ne
  have e := Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  rw [Int.natAbs_pow] at e
  exact (Nat.lt_pow_self (by decide : 1 < Int.natAbs 3)).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) e)

theorem nine {x y z : ℤ} (d : 3 ∣ x^2+4*y^2+36*z^2) : 3 ∣ x ∧ 3 ∣ y := by
  have a := sq3 x
  have b := sq3 y
  omega

theorem reg_1_4_36 : Regular (D 4 36) := by
  intro n hn h
  by_cases f : 4 ∣ n
  · obtain ⟨m,rfl⟩ := f
    have g : Local (D 1 9) m := divide_first (p:=2) (by decide) (by decide) h
    obtain ⟨s,e⟩ := reg_1_1_9 _ (show 0 < m by omega) g
    change (D 1 9).q s = m at e
    rw [valD] at e
    exact repD (2*s.a) s.b s.c (by linarith)
  by_cases g : 3 ∣ n
  · have dv : 9 ∣ n := by
      obtain ⟨x,y,z,e⟩ := shape h (p:=3) (by decide) 2
      obtain ⟨⟨u,rfl⟩,v,rfl⟩ := nine (x:=x) (y:=y) (z:=z) (by omega)
      rw [show (3*u)^2+4*(3*v)^2+36*z^2=9*(u^2+4*v^2+4*z^2) by ring] at e
      omega
    obtain ⟨m,rfl⟩ := dv
    let M : Map3 := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,3⟩⟩
    have inc : M.Check (D 4 4) (D 4 36) 1 1 := by decide +revert
    have d : Descent (D 4 36) M 3 1 := by
      intro s u
      rw [valD,one_mul] at u
      have v := nine (x:=s.a) (y:=s.b) (z:=s.c) (by omega)
      simp only [Map3.Hit,M,Map3.run,zero_mul,one_mul,add_zero,zero_add]
      exact ⟨v.1,v.2,dvd_mul_right _ _⟩
    have a := descend (by decide) inc d h m (by ring)
    obtain ⟨s,e⟩ := reg_1_4_4 _ (show 0 < m by omega) a
    change (D 4 4).q s = m at e
    rw [valD] at e
    exact repD (3*s.a) (3*s.b) s.c (by linarith)
  obtain ⟨x,y,z,e⟩ := via (b:=4) (c:=4) reg_1_4_4
    ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,3⟩⟩ (A:=D 4 36) (by decide) hn h
  by_contra ns
  have k : x=0 := unbounded fun i => divisibility g ns i x y z e
  rw [k,zero_pow (by decide)] at e
  omega

end Pollock.Switch
