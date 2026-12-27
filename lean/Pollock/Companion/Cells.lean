module

public import Pollock.Companion.States
public import Pollock.Companion.Geometry

/-! Exact adverse-corner tests, including the transfer to unit cells. -/
@[expose] public section
namespace Pollock.Companion

structure Corners (f : Triple) (y z h v w q j : ℕ) : Prop where
  split : v*w = R
  third : q ∣ 3^17
  pos : 0 < f.a
  sorted : f.a ≤ f.b ∧ f.b ≤ f.c
  largest : f.c*(q*w) ≤ 4*R
  low : z+h ≤ j*w
  high : j*w < y+z
  lower : (y+z+h-j*w)^3 + 2*f.C*(q*w)^3 + 2^46 ≤ y^3
  upper : (y+h)^3 ≤ (y+h+z-j*w)^3 + (2*f.C+6*f.a^3)*(q*w)^3

theorem mono_deficit {x y a b : ℕ} (hx : a ≤ x) (hy : a ≤ b) (h : x ≤ y) :
    x^3+(y-b)^3 ≤ y^3+(x-a)^3 := by
  have v : x^3+(y-a)^3 ≤ y^3+(x-a)^3 := by
    have t := mono_cube (Nat.cast_nonneg a) (by exact_mod_cast hx : (a:ℝ) ≤ x)
      (by exact_mod_cast h : (x:ℝ) ≤ y)
    have u : (x:ℝ)^3+(↑(y-a:ℕ):ℝ)^3 ≤ (y:ℝ)^3+(↑(x-a:ℕ):ℝ)^3 := by
      rw [Nat.cast_sub (hx.trans h),Nat.cast_sub hx]
      linarith
    exact_mod_cast u
  exact le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left hy y) _) _) v

theorem Corners.cell {f : Triple} {y z h v w q j a b : ℕ}
    (C : Corners f y z h v w q j) (hy : y ≤ a) (ha : a < y+h)
    (hz : z ≤ b) (hb : b < z+h) : Box f a b v w q j := by
  have lo := C.low
  have hi := C.high
  refine ⟨C.split,C.third,C.pos,C.sorted,C.largest,by omega,by omega,?_,?_⟩
  · have t := mono_deficit (show j*w-(z+h) ≤ y by omega)
      (show j*w-(z+h) ≤ j*w-(b+1) by omega) hy
    rw [show a-(j*w-(b+1)) = a+b+1-j*w by omega,
      show y-(j*w-(z+h)) = y+z+h-j*w by omega] at t
    have u := C.lower
    omega
  · have t := mono_deficit (show j*w-b ≤ a+1 by omega)
      (show j*w-b ≤ j*w-z by omega) (show a+1 ≤ y+h by omega)
    rw [show y+h-(j*w-z) = y+h+z-j*w by omega,
      show a+1-(j*w-b) = a+1+b-j*w by omega] at t
    have u := C.upper
    omega

end Pollock.Companion
