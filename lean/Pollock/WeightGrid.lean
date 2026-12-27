module

public import Pollock.LogBounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt

/-! Integer bounds for the weights in Chandee's inequality.
    The search routines are accelerators. Each answer is checked against
    its defining integer inequalities. No external tables are read. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

def scale : ℕ := 100000000

def grow (m k a : ℕ) := if 2^(a+k) ≤ m then a+k else a

def trialBits (m : ℕ) : ℕ :=
  let f := grow m
  let a := f 2048 (f 4096 (f 8192 (f 16384 (f 32768 0))))
  let b := f 64 (f 128 (f 256 (f 512 (f 1024 a))))
  f 1 (f 2 (f 4 (f 8 (f 16 (f 32 b)))))

def bits (n : ℕ) :=
  let m := n^4096
  let a := trialBits m
  if 2^a ≤ m ∧ m < 2^(a+1) then a else Nat.log2 m

def iterate (m y : ℕ) := (y+m/y)/2
def quick (m : ℕ) :=
  let x := 64*scale
  let f := iterate m
  let g := fun y => f (f (f (f (f (f y)))))
  g (g x)
def root (n : ℕ) :=
  let m := n*scale^2
  let y := quick m
  if y^2 ≤ m ∧ m < (y+1)^2 then y else Nat.sqrt m

def p5 (a b : ℕ) : ℕ :=
  120*b^5 + 120*a*b^4 + 60*a^2*b^3 + 20*a^3*b^2 + 5*a^4*b + a^5

def p6 (a b : ℕ) : ℕ := 5*b*p5 a b + a^6

def up (X n k : ℕ) :=
  let a := bits n
  let b := 2*(bits X+1)
  240*b^4*(b-2*a)*scale^2 / (k*root n*p5 a b) + 1

def down (X n k : ℕ) :=
  let a := bits n+1
  let b := 2*bits X
  1200*b^5*(b-2*a)*scale^2 / (k*(root n+1)*p6 a b)

def budget (fn : ℕ → ℕ → ℕ → ℕ) (X p : ℕ) :=
  ∑ r ∈ Finset.range 12, if p^(r+1) ≤ X then fn X (p^(r+1)) (r+1) else 0

def trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def pick (p : ℕ) : Bool := 2 < p && trial.all (fun d => p ≤ d || p%d != 0)

def sumBudget (X : ℕ) :=
  ∑ p ∈ Finset.range (X+1), if pick p then budget up X p else 0

theorem scale_pos : 0 < scale := by decide

theorem bits_eq {n : ℕ} (hn : 0 < n) : bits n = Nat.log2 (n^4096) := by
  unfold bits
  dsimp only
  split
  · exact ((Nat.log2_eq_iff (by positivity : n^4096 ≠ 0)).mpr (by assumption)).symm
  · rfl

theorem bits_bounds {n : ℕ} (hn : 0 < n) :
    (bits n:ℝ)*L 2 ≤ 4096*L n ∧ 4096*L n ≤ ((bits n:ℝ)+1)*L 2 := by
  rw [bits_eq hn]
  have a := Lmono (by positivity)
    (Nat.log2_self_le (by positivity : n^4096 ≠ 0))
  have b := Lmono (show 0 < n^4096 by positivity) Nat.lt_log2_self.le
  rw [Lpow, Lpow] at a b
  push_cast at a b
  exact ⟨a,b⟩

set_option exponentiation.threshold 4096 in
theorem bits_pos {n : ℕ} (hn : 1 < n) : 0 < bits n := by
  have h : 0 < n := by omega
  rw [bits_eq h]
  exact (Nat.le_log2 (by positivity : n^4096 ≠ 0)).mpr
    ((show 2^(0+1) ≤ n from hn).trans (Nat.le_self_pow (show (4096:ℕ) ≠ 0 by decide) n))

theorem root_bounds (n : ℕ) :
    root n ^ 2 ≤ n*scale^2 ∧ n*scale^2 < (root n+1)^2 := by
  unfold root
  dsimp only
  split
  · assumption
  · exact ⟨by rw [sq]; exact Nat.sqrt_le _, Nat.lt_succ_sqrt' _⟩

theorem root_pos {n : ℕ} (hn : 0 < n) : 0 < root n := by
  have e := (root_bounds n).2
  by_contra! h
  rw [show root n = 0 by omega] at e
  have h' : 0 < n*scale^2 := Nat.mul_pos hn (pow_pos scale_pos _)
  omega

theorem root_comparison (n : ℕ) :
    (root n:ℝ) ≤ Real.sqrt n*scale ∧ Real.sqrt n*scale ≤ (root n:ℝ)+1 := by
  have e : Real.sqrt (↑(n*scale^2):ℝ) = Real.sqrt n*scale := by
    push_cast
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  rw [← e,Real.le_sqrt (by positivity) (by positivity),Real.sqrt_le_iff]
  exact ⟨by exact_mod_cast (root_bounds n).1,by positivity,by exact_mod_cast (root_bounds n).2.le⟩

theorem Lpos {n : ℕ} (hn : 1 < n) : 0 < L n :=
  Real.log_pos (by exact_mod_cast hn)

def z (X n : ℕ) := L n/(2*L X)

theorem z_bounds {X n : ℕ} (hx : 1 < X) (hn : 0 < n) (h : n ≤ X) :
    0 ≤ z X n ∧ z X n ≤ 1/2 := by
  have ex := Lpos hx
  unfold z
  constructor
  · exact div_nonneg (Lnonneg hn) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [Lmono hn h]

theorem z_low {X n : ℕ} (hx : 1 < X) (hn : 0 < n) :
    (bits n:ℝ) / (2*((bits X:ℝ)+1)) ≤ z X n := by
  have he := Lpos hx
  have a := (bits_bounds hn).1
  have b := (bits_bounds (by omega : 0 < X)).2
  unfold z
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (bits X:ℝ)+1),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (bits n))]

theorem z_high {X n : ℕ} (hx : 1 < X) (hn : 0 < n) :
    z X n ≤ ((bits n:ℝ)+1) / (2*(bits X:ℝ)) := by
  have he := Lpos hx
  have hp := bits_pos hx
  have a := (bits_bounds hn).2
  have b := (bits_bounds (by omega : 0 < X)).1
  unfold z
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (bits X)),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (bits n:ℝ)+1)]

theorem exp_lower {a b : ℕ} (hb : 0 < b) :
    (p5 a b:ℝ) ≤ 120*(b:ℝ)^5*Real.exp ((a:ℝ)/b) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (a:ℝ)/b) 6) (by positivity))
  norm_num [p5,Finset.sum_range_succ,Nat.factorial]
  field_simp
  exact le_of_eq (by ring)

theorem exp_upper {a b : ℕ} (hb : 0 < b) (h : 2*a ≤ b) :
    600*(b:ℝ)^6*Real.exp ((a:ℝ)/b) ≤ (p6 a b:ℝ) := by
  have hn : (a:ℝ)/b ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : a ≤ b)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_bound' (by positivity) hn (show 0 < 6 by decide)) (by positivity)) ?_
  norm_num [p6,p5,Finset.sum_range_succ,Nat.factorial]
  field_simp
  ring_nf
  gcongr
  norm_num

end Pollock.Chandee
