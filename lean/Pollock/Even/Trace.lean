module

public import Pollock.Stabilizer.Transport

/-! The class-count calculation with unrestricted dyadic stabilizer.
    At the four levels where it matters, 19 excludes rational order four.
    The formula counts primitive Hurwitz quaternions up to sign. -/
@[expose] public section
namespace Pollock.Even

def signs (x : ℕ) : ℕ := if x = 0 then 1 else 2

def finalSquare (t : ℕ) :=
  let z := Nat.sqrt t
  if z*z = t then signs z else 0

def r₂ (m : ℕ) := (((List.range (Nat.sqrt m + 1)).map fun y =>
  signs y * finalSquare (m - y*y))).sum

def r₃ (k : ℕ) := (((List.range (Nat.sqrt k + 1)).map fun x =>
  signs x * r₂ (k - x*x))).sum

def factors : List ℕ := [1,3,5,13,15,19,39,57,65,95,195,247,285,741,1235,3705]

theorem listed : ∀ x : ℕ, x ∈ factors ↔ x ∣ 3705 := by
  have h : ∀ i j : Fin 61, let x := 61*i.val+j.val
      x ∈ factors ↔ x ∣ 3705 := by decide +kernel
  intro x
  by_cases he : x ≤ 3705
  · have e := h ⟨x/61,by omega⟩ ⟨x%61,by omega⟩
    change 61*(x/61)+x%61 ∈ factors ↔ 61*(x/61)+x%61 ∣ 3705 at e
    simpa only [Nat.div_add_mod] using e
  · have no : ¬ x ∣ 3705 := fun w => he (Nat.le_of_dvd (by decide) w)
    simp [factors,no]
    omega

def lines (k p : ℕ) :=
  if p ∣ k then 1 else if (p-k%p)^((p-1)/2)%p = 1 then 2 else 0

def fixed (a k : ℕ) : ℕ :=
  lines k 3 ^ flag a 3 * lines k 5 ^ flag a 5 *
  lines k 13 ^ flag a 13 * lines k 19 ^ flag a 19

def involutions (a k : ℕ) :=
  let w := fixed a k
  if w = 0 then 0 else r₃ k / 2 * w

def pure (a : ℕ) := (factors.map fun d =>
  if d ∣ a then involutions a d + involutions a (2*d) else 0).sum

def flips (a : ℕ) := 2^(flag a 3 + flag a 5 + flag a 13 + flag a 19)

def numerator (a : ℕ) :=
  H a * 2^flag a 19 * flips a + (if 5 ∣ a then 0 else 8*flips a) + pure a

def classes (a : ℕ) := numerator a / (24 * flips a)

set_option maxHeartbeats 4000000 in
theorem trace_values : classes 247 = 6 ∧ classes 741 = 11 ∧
    classes 1235 = 13 ∧ classes 3705 = 24 := by decide +kernel

end Pollock.Even
