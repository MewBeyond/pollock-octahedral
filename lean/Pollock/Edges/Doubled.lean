module

public import Pollock.Edges.Primitive

/-! Doubled coordinates and trace in the integral basis of the order. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Orbit.Split

abbrev Triple := ℤ × ℤ × ℤ

def tr (q : Element) := 2*q.a+q.d
def vec (q : Element) : Triple := (2*q.b+q.d,2*q.c+q.d,q.d)
def sq3 (v : Triple) := v.1^2+v.2.1^2+v.2.2^2

theorem norm (q : Element) : (4:ℤ)*size q = tr q^2 + sq3 (vec q) := by
  rw [cast_size]
  unfold weight tr vec sq3
  dsimp
  ring

theorem two_trace (q : Element) (h : 2 ∣ size q) : 2 ∣ (tr q).natAbs := by
  have even (z : ℤ) : z^2%2 = z%2 := by
    rw [pow_two,Int.mul_emod]
    have e : z%2 = 0 ∨ z%2 = 1 := by omega
    rcases e with e|e <;> rw [e] <;> decide
  have e := cast_size q
  unfold weight at e
  have hd := even q.d
  unfold tr
  by_cases hd' : q.d%2 = 0
  · omega
  have odd (a : ℤ) : (a^2+a*q.d)%2 = 0 := by
    rw [Int.add_emod,even,Int.mul_emod,show q.d%2 = 1 by omega,mul_one]
    omega
  have ha := odd q.a
  have hb := odd q.b
  have hc := odd q.c
  omega

theorem oppose (q : Element) : tr (opposite q) = -tr q := by
  simp [opposite,sub,Hurwitz.scalar,tr]
  ring

theorem unique_coordinates {q r : Element} (h : tr q = tr r) (w : vec q = vec r) : q = r := by
  unfold tr at h
  simp [vec] at w
  apply Hurwitz.H.ext <;> omega

def decode (t : ℤ) (v : Triple) : Element :=
  ⟨(t-v.2.2)/2,(v.1-v.2.2)/2,(v.2.1-v.2.2)/2,v.2.2⟩

def fits (t : ℤ) (v : Triple) :=
  (t-v.2.2)%2 = 0 ∧ (v.1-v.2.2)%2 = 0 ∧ (v.2.1-v.2.2)%2 = 0

theorem matched (q : Element) : fits (tr q) (vec q) := by
  simp [fits,tr,vec]

theorem back {t : ℤ} {v : Triple} (h : fits t v) :
    tr (decode t v) = t ∧ vec (decode t v) = v := by
  rcases v with ⟨a,b,c⟩
  simp only [fits] at h
  simp only [decode,tr,vec,Prod.mk.injEq]
  simp only [and_true]
  omega

theorem sq_nonnegative (v : Triple) : 0 ≤ sq3 v := by unfold sq3;positivity

theorem bound (q : Element) : (tr q).natAbs^2 ≤ 4*size q := by
  rw [← Int.ofNat_le]
  push_cast
  rw [sq_abs,norm]
  exact le_add_of_nonneg_right (sq_nonnegative _)

variable {R : Type*} [Field R] (D : Data R)

theorem trace_image (q : Element) : diag (image D q) = (tr q:R) := by
  simp [diag,image,block,eval,Data.block,tr]
  linear_combination (q.d:R)*D.half

theorem scalar_image (q : Element) : central (image D q) ↔
    ((vec q).1:R) = 0 ∧ ((vec q).2.1:R) = 0 ∧ ((vec q).2.2:R) = 0 := by
  let B := image D q
  have e : D.vector B = ⟨q.b + D.t*q.d,q.c + D.t*q.d,D.t*q.d⟩ := D.scale_vector _ _
  constructor
  · rintro ⟨h,g,w⟩
    have h₁ := congrArg Lattice.V.x e
    have h₂ := congrArg Lattice.V.y e
    have h₃ := congrArg Lattice.V.z e
    simp [Data.vector,B,h,g,w] at h₁ h₂ h₃
    simp only [vec]
    push_cast
    refine ⟨?_,?_,?_⟩
    · linear_combination -2*h₁ - (q.d:R)*D.half
    · linear_combination -2*h₂ - (q.d:R)*D.half
    · exact h₃.resolve_left (right_ne_zero_of_mul (D.half.trans_ne one_ne_zero))
  simp only [vec]
  push_cast
  rintro ⟨h,g,w⟩
  have b : (q.b:R) = 0 := by linear_combination D.t*h - (q.b:R)*D.half - D.t*w
  have c : (q.c:R) = 0 := by linear_combination D.t*g - (q.c:R)*D.half - D.t*w
  simp [image,block,eval,Data.block,central,b,c,w]

end Pollock.Edges
