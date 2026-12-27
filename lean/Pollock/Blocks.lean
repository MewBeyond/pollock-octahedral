module

public import Pollock.Counter

/-! Exact finite support up to a cutoff. Each equality checks both inclusion
    and exclusion of bits. A row records the count, the last omission and
    the complete interval following it. -/
@[expose] public section
noncomputable section
namespace Pollock.Blocks

open Counter

def Exact (k w b : ℕ) := ∀ n < w, b.testBit n = true ↔ Rep k n

def Stage (k w a j : ℕ) := ∀ n < w, a.testBit n = true ↔
    ∃ i r, i < j ∧ n = oct i+r ∧ Rep k r

theorem root (w : ℕ) : Exact 0 w 1 := by
  intro n _
  change (2^0 : ℕ).testBit n = true ↔ n = 0
  rw [Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

theorem empty (k w : ℕ) : Stage k w 0 0 := by
  intro n _
  simp

def block (b a start : ℕ) : ℕ → ℕ
  | 0 => a
  | j+1 => block b a start j ||| (b <<< oct (start+j))

def trim (x w : ℕ) := x &&& ((1 <<< w)-1)

theorem block_exact {k w b a start : ℕ} (hb : Exact k w b) (ha : Stage k w a start)
    (len : ℕ) : Stage k w (block b a start len) (start+len) := by
  induction len with
  | zero => exact ha
  | succ j ih =>
    intro n h
    rw [block,Nat.testBit_or,Bool.or_eq_true,ih n h,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,hb _ (by omega)]
    constructor
    · rintro (⟨i,r,e,t,g⟩|⟨e,g⟩)
      · exact ⟨i,r,by omega,t,g⟩
      · exact ⟨start+j,_,by omega,by omega,g⟩
    · rintro ⟨i,r,e,t,g⟩
      by_cases he : i < start+j
      · exact Or.inl ⟨i,r,he,t,g⟩
      · rw [show start+j = i by omega]
        exact Or.inr ⟨by omega, by rwa [show n-oct i = r by omega]⟩

theorem step (k w b a start len t : ℕ) (hb : Exact k w b) (ha : Stage k w a start)
    (h : trim (block b a start len) w = t) : Stage k w t (start+len) := by
  subst t
  intro n hn
  simp only [trim,Nat.testBit_and,Bool.and_eq_true,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_true hn,and_true]
  exact block_exact hb ha len n hn

theorem oct_mono : Monotone oct := by
  apply monotone_nat_of_le_succ
  intro n
  rw [oct_succ]
  omega

theorem close (k w b j : ℕ) (ha : Stage k w b j) (he : Nat.ble w (oct j) = true) :
    Exact (k+1) w b := by
  have eh := Nat.ble_eq.mp he
  intro n hn
  rw [ha n hn,Rep]
  constructor
  · rintro ⟨i,r,_,h,h'⟩
    exact ⟨i,r,h,h'⟩
  · rintro ⟨i,r,h,h'⟩
    refine ⟨i,r,?_,h,h'⟩
    by_contra! e
    have := oct_mono e
    omega

theorem interval (k b lo hi : ℕ) (hb : Exact k (hi+1) b)
    (h : b >>> lo = (1 <<< (hi+1-lo))-1) : Covers k lo hi := by
  intro n l u
  have hn := congrArg (fun x : ℕ => x.testBit (n-lo)) h
  simp only [Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le l,decide_eq_true (by omega : n-lo < hi+1-lo)] at hn
  exact (hb _ (by omega : n < hi+1)).mp hn

def Row (k hi last size : ℕ) : Prop :=
  (holes k (hi+1)).card = size ∧ ¬ Rep k last ∧ Covers k (last+1) hi

theorem row (k b hi last size n : ℕ) (hb : Exact k (hi+1) b)
    (h₁ : Nat.ble (hi+1) (32*n) = true) (h₂ : Nat.ble (32*n+1) (2^32-1) = true)
    (h₃ : Nat.ble last hi = true)
    (h : count n (omitted (hi+1) b) = size)
    (e : (b >>> last) &&& 1 = 0)
    (g : b >>> (last+1) = (1 <<< (hi+1-(last+1)))-1) : Row k hi last size := by
  have a := Nat.ble_eq.mp h₁
  have b' := Nat.ble_eq.mp h₂
  have c := Nat.ble_eq.mp h₃
  refine ⟨(holes_card a (by omega) hb).trans h,?_,interval k b _ hi hb g⟩
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow] at e
  intro hr
  have ht := (hb _ (by omega : last < hi+1)).mpr hr
  rw [Nat.testBit_eq_decide_div_mod_eq,e] at ht
  contradiction

end Pollock.Blocks
