module

public import Pollock.Basic

/-! Small residue sets and the two short moves modulo 324. -/
@[expose] public section
namespace Pollock

def translate (c b : ℕ) : ℕ → ℕ
  | 0 => b
  | j+1 => translate c b j ||| (b <<< (raw (j+1) % c))

theorem translate_spec {c b : ℕ} (j n : ℕ) (h : (translate c b j).testBit n = true) :
    ∃ i r, b.testBit r = true ∧ n = raw i % c + r := by
  induction j with
  | zero => exact ⟨0,n,h,by simp [raw]⟩
  | succ j ih =>
    simp only [translate, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨he,h⟩
    · exact ih h
    · exact ⟨j+1, _, h, by omega⟩

def localBits (c : ℕ) : ℕ := translate c (translate c 1 (c-1)) (c-1)

theorem localBits_spec {c n : ℕ} (h : (localBits c).testBit n = true) :
    ∃ x y, raw x + raw y ≡ n [MOD c] := by
  obtain ⟨x,r,hr,rfl⟩ := translate_spec (c := c) (b := translate c 1 (c-1)) (c-1) n h
  obtain ⟨y,s,hs,rfl⟩ := translate_spec (c := c) (b := 1) (c-1) r hr
  change (2^0 : ℕ).testBit s = true at hs
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hs
  rw [← hs, Nat.add_zero]
  exact ⟨x,y,((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).symm⟩

set_option maxHeartbeats 2500000 in
theorem shortModuli : ∀ c : Fin 94, c.val % 2 = 1 → c.val % 3 ≠ 0 →
    (localBits c ||| (localBits c >>> c.val)) &&& (2^c.val-1) = 2^c.val-1 := by
  decide +kernel

theorem smallLocal {c : ℕ} (hc : c ≤ 93) (ho : c%2 = 1) (ht : c%3 ≠ 0) (n : ℕ) :
    ∃ x y, raw x + raw y ≡ n [MOD c] := by
  have lt := Nat.mod_lt n (by omega : 0 < c)
  have hh := shortModuli ⟨c,by omega⟩ ho ht
  have aux := congrArg (fun a : ℕ => a.testBit (n%c)) hh
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, decide_eq_true lt, Bool.and_true, Bool.or_eq_true] at aux
  rcases aux with hx | hx
  · obtain ⟨x,y,h⟩ := localBits_spec hx
    exact ⟨x,y,h.trans (Nat.mod_modEq n c)⟩
  · obtain ⟨x,y,h⟩ := localBits_spec hx
    exact ⟨x,y,h.trans (by simp [Nat.ModEq])⟩

theorem start27 (n : ℕ) : ∃ x y, raw x + raw y ≡ 3*n [MOD 27] ∧
    y^2 ≡ 205*x^2+34 [MOD 27] := by
  have key : ∀ t : Fin 9, ∃ a b : Fin 27, (raw a + raw b) % 27 = 3*t.val ∧
      b.val^2 % 27 = (205*a.val^2+34)%27 := by decide +kernel
  obtain ⟨a,b,h,g⟩ := key ⟨n%9, Nat.mod_lt _ (by decide)⟩
  exact ⟨a,b,by change _ = 3*n%(3*9); rw [Nat.mul_mod_mul_left]; exact h,g⟩

/-- A small covering of the residue circle by translates. -/
def leftMove (t j : ℕ) := (t+324*14-205*j)%324

set_option maxHeartbeats 2000000 in
theorem moves (n : ℕ) : ∃ i j : ℕ, i+205*j ≡ n [MOD 324] ∧
    (i+1)^3 + (j+1)^3 ≤ 9331 ∧ i ≤ 20 ∧ j ≤ 20 := by
  have key : ∀ t : Fin 324, ∃ j : Fin 21,
      (leftMove t j+205*j.val)%324 = t.val ∧
      (leftMove t j+1)^3+(j.val+1)^3 ≤ 9331 ∧ leftMove t j ≤ 20 := by decide +kernel
  obtain ⟨j,h,g,l⟩ := key ⟨n%324,Nat.mod_lt _ (by decide)⟩
  exact ⟨_,j,h,g,l,by omega⟩

theorem oddStrip {c : ℕ} (hc : c ≤ 93) (ho : c%2 = 1) :
    ∃ k d : ℕ, c = 3^k*d ∧ d ≤ 93 ∧ d%2 = 1 ∧ d%3 ≠ 0 := by
  have key : ∀ n : Fin 94, n.val%2 = 1 → ∃ k : Fin 5, n.val = 3^k.val*(n.val/3^k.val) ∧
      n.val/3^k.val ≤ 93 ∧ (n.val/3^k.val)%2 = 1 ∧ (n.val/3^k.val)%3 ≠ 0 := by decide +kernel
  obtain ⟨k,h⟩ := key ⟨c,by omega⟩ ho
  exact ⟨k,c/3^k.val,h⟩

end Pollock
