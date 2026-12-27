module

public import Pollock.Sharp.Bad

/-! Additional rational comparisons for the even residual. -/
@[expose] public section
namespace Pollock.Even
open Sharp

def small (p : ℕ) := p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11
instance (p : ℕ) : Decidable (small p) := by unfold small; infer_instance

def save (p : ℕ) : ℚ := if p = 3 then 50/100 else if p = 5 then 25/100 else
  if p = 7 then 14/100 else 55/1000

def error (p k : ℕ) : ℚ :=
  let n := p^k
  2*((highA 121 n k-lowA 121 n k)+(highA 900 n k-lowA 900 n k)) +
    3*(highD n k-lowD n k)

def direct (p : ℕ) : ℚ :=
  let a := lowA 121 p 1
  let b := lowA 900 p 1
  let c := lowD p 1
  max (c+cap a c) (-c+cap (a+b) c) + error p 1

def pair (p : ℕ) : ℚ :=
  let a := lowA 121 p 1
  let b := lowA 900 p 1
  let c := lowD p 1
  let z := lowA 121 (p^2) 2 + lowA 900 (p^2) 2
  3*c-lowD (p^2) 2-2*z + cap (a-b) (c-z) + error p 1 + error p 2

def tests (p : ℕ) := direct p + save p ≤ good p 1 ∧
  pair p + save p ≤ good p 1 + good p 2 ∧
  lowA 121 (p^2) 2 + lowA 900 (p^2) 2 ≤ lowD p 1

instance (p : ℕ) : Decidable (tests p) := by unfold tests; infer_instance

theorem good_grid {p : ℕ} (h : small p) : tests p := by
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

def dy : ℕ → ℕ → ℚ := fun p k => stein p k - lowD (p^k) k / (p^k:ℕ)

def plus (p : ℕ) : ℕ := match p with
  | 3 => 288
  | 5 => 471
  | 13 => 614
  | _ => 640

def minus (p : ℕ) : ℕ := match p with
  | 3 => 981
  | 5 => 876
  | 13 => 768
  | _ => 745

def invFloor (p : ℕ) : ℕ := match p with
  | 3 => 577
  | 5 => 447
  | 13 => 277
  | _ => 229

def first (p : ℕ) : ℚ :=
  max ((plus p:ℚ)/1000 + highA 121 p 1 * (invFloor p+1) / 1000)
      ((minus p:ℚ)/1000 - lowA 121 p 1 * invFloor p / 1000) - lowD p 1 / p

def special (p k : ℕ) := if k = 1 then first p else stein p k

def badCap (p : ℕ) : ℚ := if p = 3 then 73/100 else if p = 5 then 74/100 else 73/100

def steinTest (p : ℕ) :=
  p*(invFloor p)^2 ≤ 1000^2 ∧ 1000^2 ≤ p*(invFloor p+1)^2 ∧
  1000000^(plus p)*(2*(p-1))^1000 ≤ 2718281^(plus p)*p^1000 ∧
  1000000^(minus p)*(2*(p+1))^1000 ≤ 2718281^(minus p)*p^1000 ∧
  (charges special p:ℚ) ≤ Sharp.mark * badCap p

instance (p : ℕ) : Decidable (steinTest p) := by unfold steinTest; infer_instance

theorem stein_grid {p : ℕ} (h : p ∈ Chandee.exceptional) : steinTest p := by
  fin_cases h <;> decide +kernel

def offset (l : ℚ) := lowA 121 9 2 - 2*lowD 9 2*l

def coeff (l : ℚ) := lowD 3 1 - offset l

def tangent (u v f g l : ℚ) :=
  chordMax u v f g (lowA 121 3 1) (coeff l) +
    lowD 9 2*(1+l^2) - offset l

def envelope := max (tangent (-2) (-7/4) (2704/1000) (2112/1000) 2)
  (max (tangent (-7/4) (-1) (2112/1000) (l1 3) 0)
  (max (tangent (-1) 0 (l1 3) l0 (-3/2)) (tangent 0 2 l0 lr (-1))))

def defect (n k : ℕ) := 2*(highA 121 n k - lowA 121 n k) + (highD n k - lowD n k)

set_option maxHeartbeats 2000000 in
theorem extra_grid :
    charges dy 2 ≤ 241000 ∧ charges bad 3 ≤ 1197000 ∧
    0 < coeff 2 ∧ 0 < coeff 0 ∧ 0 < coeff (-3/2) ∧ 0 < coeff (-1) ∧
    envelope + defect 3 1 + defect 9 2 + 308/1000 ≤ bad 3 1 + bad 3 2 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem lower_grid :
    1247000 ≤ charges good 3 ∧ 701000 ≤ charges good 5 ∧
    257000 ≤ charges good 13 ∧ 182000 ≤ charges good 19 := by decide +kernel

end Pollock.Even
