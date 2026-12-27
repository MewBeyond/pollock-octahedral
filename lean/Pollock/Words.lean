module

public import Pollock.Extension
public import Pollock.StrictSmall

/-! Word-level specification of the two sieve modes. Indices are global.
    The positive mode begins at one, and the padded control begins at zero.
    Only the explicitly proved exceptional point is omitted by the mask. -/
@[expose] public section
namespace Pollock.Words

def term (positive : Bool) (i : ℕ) := oct (i+positive.toNat)

def valid (positive : Bool) (k n : ℕ) : Prop :=
  if positive then Strict.Sum k n else Rep k n

def tripleBit (positive : Bool) (n : ℕ) : Bool :=
  decide (∃ x y z : Fin (n+1),
    term positive x + term positive y ≤ term positive z ∧
    term positive x + term positive y + term positive z = n)

def packed (positive : Bool) (i : ℕ) : ℕ :=
  Nat.ofBits (n := 64) (fun j => tripleBit positive (64*i+j.val))

def shifted (f : ℕ → ℕ) (i d : ℕ) : ℕ :=
  let q := d/64
  let r := d%64
  if i < q then 0 else
  let head := (f (i-q) <<< r) % (2^64)
  if r = 0 ∨ i = q then head
  else head ||| (f (i-q-1) >>> (64-r))

def merge (positive : Bool) (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => merge positive f i j ||| shifted f i (term positive j)

def needed (a b i : ℕ) : ℕ :=
  Nat.ofBits (n := 64) fun j =>
    let n := 64*i+j.val
    decide (a ≤ n ∧ n ≤ b ∧ n ≠ 172398398)

def count (positive : Bool) := 370-positive.toNat

def Tests (positive : Bool) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a/64 ≤ i → i ≤ b/64 →
    (merge positive (packed positive) i (count positive) &&& needed a b i) = needed a b i

abbrev Passed := Tests false
abbrev PositivePassed := Tests true

theorem last_shift : oct 369 ≤ 2^25 ∧ 2^25 < oct 370 := by decide +kernel

variable {p : Bool} {i d j k : ℕ}

theorem zero (p : Bool) : valid p 0 0 := by
  cases p
  · exact (show Rep 0 0 from rfl)
  · exact Strict.zero

theorem adjoin {n : ℕ} (h : valid p k n) (x : ℕ) : valid p (k+1) (term p x+n) := by
  cases p
  · exact Rep.add h x
  · exact Strict.add h x

theorem packed_sound (h : (packed p i).testBit j = true) :
    j < 64 ∧ valid p 3 (64*i+j) := by
  rw [packed,Nat.testBit_ofBits] at h
  split at h
  next e =>
    rw [tripleBit,decide_eq_true_eq] at h
    obtain ⟨x,y,z,_,ez⟩ := h
    refine ⟨e,?_⟩
    have u := adjoin (adjoin (adjoin (zero p) x) y) z
    convert u using 1
    dsimp at ez
    omega
  next => contradiction

theorem shifted_sound (h : (shifted (packed p) i d).testBit j = true) :
    ∃ n : ℕ, 64*i+j = d+n ∧ valid p 3 n := by
  have e := Nat.div_add_mod d 64
  have w := Nat.mod_lt d (by decide : 0 < 64)
  have head (hh : (((packed p (i-d/64) <<< (d%64)) % (2^64))).testBit j = true)
      (hi : d/64 ≤ i) : ∃ n : ℕ, 64*i+j = d+n ∧ valid p 3 n := by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at hh
    exact ⟨_,by omega,(packed_sound hh.2.2).2⟩
  unfold shifted at h
  dsimp only at h
  split at h
  next => simp at h
  next hi =>
    split at h
    next => exact head h (by omega)
    next hr =>
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · exact head h (by omega)
      · rw [Nat.testBit_shiftRight] at h
        exact ⟨_,by omega,(packed_sound h).2⟩

theorem merge_sound (h : (merge p (packed p) i k).testBit j = true) :
    valid p 4 (64*i+j) := by
  induction k with
  | zero => simp [merge] at h
  | succ k ih =>
    rw [merge,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    obtain ⟨n,e,hn⟩ := shifted_sound h
    rw [e]
    exact adjoin hn k

theorem positive_point : Strict.Sum 4 172398398 := by
  exact Strict.add (Strict.add (Strict.add (Strict.add Strict.zero 13) 378) 427) 500

theorem exception (p : Bool) : valid p 4 172398398 := by
  cases p
  · exact Strict.forget positive_point
  · exact positive_point

theorem tests_sound {a b : ℕ} (h : Tests p a b) :
    ∀ n, a ≤ n → n ≤ b → valid p 4 n := by
  intro n lo hi
  by_cases hn : n = 172398398
  · rw [hn]
    exact exception p
  have hu := Nat.mod_lt n (by decide : 0 < 64)
  have e := Nat.div_add_mod n 64
  have hw := h (n/64) (by omega) (by omega)
  have ne : (needed a b (n/64)).testBit (n%64) = true := by
    rw [needed,Nat.testBit_ofBits,dite_eq_left hu]
    simpa only [decide_eq_true_eq,e] using And.intro lo (And.intro hi hn)
  have bbit := congrArg (fun w : ℕ => w.testBit (n%64)) hw
  simp only [Nat.testBit_and,Bool.and_eq_true,ne,and_true] at bbit
  simpa only [e] using merge_sound bbit

theorem sound {a b : ℕ} (h : Passed a b) : Covers 4 a b := tests_sound h

theorem strict_sound {a b : ℕ} (h : PositivePassed a b) : Strict.Range 4 a b := tests_sound h

end Pollock.Words
