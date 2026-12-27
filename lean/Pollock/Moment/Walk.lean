module

public import Pollock.Even.Volume

/-! Primitive quaternion count. Use the three dot products of the doubled
    vector with the orthogonal axes. A nonsquare final coordinate is
    discarded before any sign or parity tests. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Pollock.Even

def signed (x : ℕ) : List ℤ := if x = 0 then [0] else [x,-(x:ℤ)]

/-- Numerators of the coordinates of V, with common denominator 7410. -/
def latticeTest (t : ℕ) (a b c : ℤ) : Bool :=
  let u := 15*a
  let v := 19*b
  let w := 26*c
  let r := 7410*(t:ℤ)
  (17*u-5*v-10*w-r)%14820 == 0 &&
  (13*u+13*v+8*w-r)%14820 == 0 &&
  (6*u-14*v+11*w-r)%14820 == 0

def countSigns (t x y z : ℕ) : ℕ :=
  signs t * ((signed x).map fun a =>
    ((signed y).map fun b =>
      ((signed z).filter fun c => latticeTest t a b c).length).sum).sum

def rangeSum (n : ℕ) (f : ℕ → ℕ) := ((List.range (n+1)).map f).sum

def normCount (A p k : ℕ) : ℕ :=
  let o := k / k.gcd 2
  let a := A.gcd 494 * k.gcd 15
  let b := A.gcd 390 * k.gcd 19
  let c := A.gcd 285 * k.gcd 13
  let m := 4*7410*k*p*p
  rangeSum (Nat.sqrt (m/(7410*o*o))) fun j =>
    let r := m-7410*(o*j)^2
    rangeSum (Nat.sqrt (r/(15*a*a))) fun u =>
      let s := r-15*(a*u)^2
      rangeSum (Nat.sqrt (s/(19*b*b))) fun v =>
        let x := s-19*(b*v)^2
        let w := Nat.sqrt (x/(26*c*c))
        if 26*(c*w)^2 = x then countSigns (o*j) (a*u) (b*v) (c*w) else 0

def projective (A p : ℕ) :=
  ((factors.map fun k =>
    if k ∣ A then normCount A p k + normCount A p (2*k) else 0).sum)/2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem orders : projective 247 1 = 2 ∧ projective 741 1 = 2 ∧
    projective 1235 1 = 2 ∧ projective 3705 1 = 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem paths : projective 3705 7 = 20 ∧ projective 3705 11 = 12 ∧
    projective 3705 17 = 20 := by decide +kernel

end Pollock.Moment
