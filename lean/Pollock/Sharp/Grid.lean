module

public import Pollock.WeightGrid

/-! Rational intervals for the Poisson kernels. Operations on rational
    numbers in these checks reduce in the kernel. All cutoffs are strict. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Finset
open Chandee (bits root)

def lower (X n : ℕ) : ℚ := (bits n:ℚ)/(bits X+1)
def upper (X n : ℕ) : ℚ := min 1 (((bits n:ℚ)+1)/bits X)

def beta (z endValue : ℚ) (j : ℕ) : ℕ → ℚ
  | 0 => endValue
  | m+1 => (1+(j+1:ℕ)/(z+(j+1:ℕ))*beta z endValue (j+1) m)/2

def core (a b endValue : ℚ) :=
  (1-b)*(beta b endValue 0 12 + a/(2-a)*beta (2-a) endValue 0 12)

def lowA (X n k : ℕ) : ℚ :=
  if n < X then
    core (lower X n) (upper X n) 0 * Chandee.scale / (k*((root n:ℚ)+1))
  else 0

def highA (X n k : ℕ) : ℚ :=
  if n < X then
    core (upper X n) (lower X n) 1 * Chandee.scale / ((k:ℚ)*root n)
  else 0

def firstTwo (n : ℕ) (a b : ℚ) : ℚ :=
  1+a/(1+a)/20-(n:ℚ)/1600*(b/(2-b)+b/(3-b)/20)

def lowD (n k : ℕ) : ℚ :=
  max 0 (firstTwo n (lower 1600 n) (upper 1600 n)) / ((n:ℚ)*k)

def highD (n k : ℕ) : ℚ :=
  (firstTwo n (upper 1600 n) (lower 1600 n)+1/400)/((n:ℚ)*k)

def cap (v c : ℚ) : ℚ :=
  if 4*c ≤ |v| then 2*|v|-4*c else v^2/(4*c)

def unram (a b c : ℚ) := max (3*c + cap (a-b) c) (-c + cap (a+b) c)

def l2 : ℕ → ℚ
  | 3 => 2710/1000
  | 5 => 2070/1000
  | 13 => 1420/1000
  | _ => 1270/1000

def l1 : ℕ → ℚ
  | 3 => 1265/1000
  | 5 => 1165/1000
  | 13 => 995/1000
  | _ => 945/1000

def l0 : ℚ := 694/1000
def lr : ℚ := 350/1000

def chordMax (u v f g a c : ℚ) :=
  let s := (g-f)/(v-u)
  f-u*s+c+(s+a)^2/(4*c)

def ram (p : ℕ) (a c : ℚ) := max
  (chordMax (-2) (-1) (l2 p) (l1 p) a c)
  (max (chordMax (-1) 0 (l1 p) l0 a c) (chordMax 0 2 l0 lr a c))

def good (p k : ℕ) : ℚ :=
  let n := p^k
  let a := lowA 121 n k
  let b := lowA 900 n k
  let c := lowD n k
  unram a b c + 2*((highA 121 n k-a)+(highA 900 n k-b)) + 3*(highD n k-c)

def bad (p k : ℕ) : ℚ :=
  let n := p^k
  let a := lowA 121 n k
  let c := lowD n k
  (if k = 1 then ram p a c else c + cap a c) +
    2*(highA 121 n k-a) + (highD n k-c)

def stein (p k : ℕ) : ℚ := highA 121 (p^k) k * Chandee.scale / root (p^k)
def tame (p k : ℕ) : ℚ := if k%2 = 1 then highD (p^k) k else 0

def mark := 1000000

def charges (f : ℕ → ℕ → ℚ) (p : ℕ) : ℕ :=
  ∑ j ∈ range 10, if p^(j+1) < 1600 then ⌈(mark:ℚ)*f p (j+1)⌉₊ else 0

def primesOdd : Finset ℕ := (range 1600).filter (fun p => Chandee.pick p = true)
def total := ∑ p ∈ primesOdd, charges good p

set_option maxHeartbeats 0 in
theorem grid :
    total ≤ 6850000 ∧
    1240000 ≤ charges good 3 ∧ 700000 ≤ charges good 5 ∧
    250000 ≤ charges good 13 ∧ 180000 ≤ charges good 19 ∧
    charges bad 3 ≤ 1200000 ∧ charges bad 5 ≤ 980000 ∧
    charges bad 13 ≤ 930000 ∧ charges bad 19 ≤ 930000 ∧
    charges stein 2 ≤ 560000 ∧ charges tame 2 ≤ 560000 ∧
    0 < lowD 3 1 ∧ 0 < lowD 5 1 ∧ 0 < lowD 13 1 ∧ 0 < lowD 19 1 := by
  decide +kernel

end Pollock.Sharp
