module

public import Pollock.Basic

/-! Positive indices, the greedy interval shift, and proof rules for translated
    subintervals. Only support, never an absence test, uses pruned tables. -/
@[expose] public section
namespace Pollock.Strict

def Sum (k n : ℕ) := ∃ f : Fin k → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i)

def Range (k lo hi : ℕ) := ∀ n, lo ≤ n → n ≤ hi → Sum k n

theorem zero : Sum 0 0 := ⟨fun _ => 1,fun _ => Nat.one_pos,by simp⟩

theorem add {k n : ℕ} (h : Sum k n) (i : ℕ) : Sum (k+1) (oct (i+1)+n) := by
  obtain ⟨f,hp,rfl⟩ := h
  refine ⟨Fin.cons (i+1) f,?_,by simp [Fin.sum_univ_succ]⟩
  intro t
  cases t using Fin.cases with
  | zero => simp
  | succ j => simpa using hp j

theorem join (k a b c : ℕ) (l : Range k a b) (r : Range k (b+1) c) :
    Range k a c := by
  intro n hn hu
  rcases le_or_gt n b with h | h
  · exact l n hn h
  · exact r n h hu

theorem greedy {k a b : ℕ} (h : Range k a b) (j : ℕ) (pos : 0 < j)
    (fit : 2*j*(j-1)+a ≤ b) : Range (k+1) (a+1) (b+oct j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro n lo hi
    by_cases he : j = 0
    · subst j
      rw [show oct (0+1) = 1 by decide] at hi
      have q := add (h (n-1) (by omega) (by omega)) 0
      rwa [show oct (0+1) = 1 by decide, Nat.add_sub_of_le (by omega : 1 ≤ n)] at q
    rw [Nat.add_sub_cancel] at fit
    by_cases small : n ≤ b + oct j
    · have hx := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_succ j)) (Nat.sub_le j 1)
      exact ih (by omega) ((Nat.add_le_add_right hx _).trans fit) n lo small
    have hn : oct (j+1)+a ≤ n := by
      rw [oct_succ,show 2*j*(j+1) = 2*(j+1)*j by ring]
      omega
    have q := add (h (n-oct (j+1)) (by omega) (by omega)) j
    rwa [Nat.add_sub_of_le (by omega : oct (j+1) ≤ n)] at q

/-- Every one bit at offset j witnesses a positive sum equal to a+j. -/
def Bits (k a v : ℕ) : Prop := ∀ j, v.testBit j = true → Sum k (a+j)

theorem root : Bits 0 0 1 := by
  intro j hj
  change (2^0:ℕ).testBit j = true at hj
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hj
  subst j
  exact zero

theorem empty (k a : ℕ) : Bits k a 0 := by simp [Bits]

theorem union (k a v w : ℕ) (h : Bits k a v) (t : Bits k a w) :
    Bits k a (Nat.lor v w) := by
  intro i hi
  change (v ||| w).testBit i = true at hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (h i) (t i)

def move (a b i v : ℕ) :=
  if Nat.ble b (a+oct (i+1)) then v <<< (a+oct (i+1)-b)
  else v >>> (b-(a+oct (i+1)))

theorem slide (k a b i v : ℕ) (h : Bits k a v) : Bits (k+1) b (move a b i v) := by
  intro n hn
  unfold move at hn
  split at hn
  next hx =>
    have ht := Nat.ble_eq.mp hx
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hn
    have e := add (h _ hn.2) i
    convert e using 1
    omega
  next hx =>
    have ht : ¬ b ≤ a+oct (i+1) := fun h => hx (Nat.ble_eq.mpr h)
    rw [Nat.testBit_shiftRight] at hn
    have e := add (h _ hn) i
    convert e using 1
    omega

def mask (width : ℕ) := (1 <<< width)-1

theorem trim (k a v w width : ℕ) (h : Bits k a v)
    (e : v &&& mask width = w) : Bits k a w := by
  intro n hn
  rw [← e,Nat.testBit_and,Bool.and_eq_true] at hn
  exact h _ hn.1

theorem close (k a b v : ℕ) (h : Bits k a v)
    (e : (v &&& mask (b+1-a) == mask (b+1-a)) = true) : Range k a b := by
  have e' := eq_of_beq e
  have hd := trim k a v _ (b+1-a) h e'
  intro n lo hi
  have t := hd (n-a) (by
    rw [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega)
  rwa [Nat.add_sub_of_le lo] at t

theorem point (a x y z u : ℕ) (h : Nat.ble a (oct (x+1)+oct (y+1)+oct (z+1)+oct (u+1)) = true) :
    Bits 4 a (1 <<< (oct (x+1)+oct (y+1)+oct (z+1)+oct (u+1)-a)) := by
  intro n hn
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hn
  have := Nat.ble_eq.mp h
  have e := add (add (add (add zero x) y) z) u
  convert e using 1
  omega

end Pollock.Strict
