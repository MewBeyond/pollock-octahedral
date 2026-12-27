module

public import Pollock.Seven
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The data of the quadratic field and the square multiplier. -/
@[expose] public section
noncomputable section
namespace Pollock

structure Shape (m : ℕ) where
  g : ℕ
  A : ℕ
  t : ℕ
  s : ℕ
  gcd_eq : g = m.gcd 3705
  level : g*A = 3705
  split : g*t*s^2 = m
  squarefree : Squarefree t
  primeTo : (t*s).Coprime (2*A)
  tp : 0 < t
  sp : 0 < s
  ap : 0 < A

theorem hasShape {m : ℕ} (ho : m%2 = 1) : Nonempty (Shape m) := by
  let g := m.gcd 3705
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (by decide)
  let A := 3705 / g
  have ea : g*A = 3705 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hm : g*(m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  obtain ⟨s,t,h,ht⟩ := exists_sq_mul_squarefree (m/g)
  have e : g*t*s^2 = m := by
    calc
      _ = g*(s^2*t) := by ring
      _ = m := by rw [h,hm]
  have cm : Nat.Coprime m 2 := by
    apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, ho]
    decide
  have hc : (m/g).Coprime A := Nat.coprime_div_gcd_div_gcd gp
  have hdiv : t*s ∣ m/g := ⟨s,by rw [← h]; ring⟩
  have hg : m/g ∣ m := ⟨g,by rw [mul_comm]; exact hm.symm⟩
  have cp := (Nat.Coprime.of_dvd_left (hdiv.trans hg) cm).mul_right
    (Nat.Coprime.of_dvd_left hdiv hc)
  have mp : 0 < m := by omega
  have tp : 0 < t := by
    by_contra! hf
    rw [show t = 0 by omega, mul_zero, zero_mul] at e
    omega
  have sp : 0 < s := by
    by_contra! hf
    rw [show s = 0 by omega] at e
    simp at e
    omega
  have ap : 0 < A := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf, mul_zero] at ea
    contradiction
  exact ⟨⟨g,A,t,s,rfl,ea,e,ht,cp,tp,sp,ap⟩⟩

def flag (a p : ℕ) : ℕ := if p ∣ a then 1 else 0

/-- Class and reciprocal-probability bound. The reciprocal stabilizer sum
    is H a * 2^(flag a 19) / 8. -/
def H (a : ℕ) := 2^flag a 3 * 3^flag a 5 * 7^flag a 13 * 5^flag a 19

def Delta {m : ℕ} (q : Shape m) : ℕ := 8*q.A*q.t

theorem flag_le (a p : ℕ) : flag a p ≤ 1 := by unfold flag; split <;> decide

theorem decompose {m : ℕ} (q : Shape m) :
    q.A = 3^flag q.A 3 * 5^flag q.A 5 * 13^flag q.A 13 * 19^flag q.A 19 := by
  have key : ∀ i j : Fin 61, let a := 61*i.val+j.val
      a ∣ 3705 → a = 3^flag a 3 * 5^flag a 5 * 13^flag a 13 * 19^flag a 19 := by
    decide +kernel
  have hd : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 3705) hd
  have r := key ⟨q.A/61,by omega⟩ ⟨q.A%61,by omega⟩
  dsimp only at r
  rw [show 61*(q.A/61)+q.A%61 = q.A by omega] at r
  exact r hd

def L (n : ℕ) : ℝ := Real.log (n : ℝ)

theorem Lmul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : L (x*y) = L x + L y := by
  unfold L
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem Lpow (x k : ℕ) : L (x^k) = (k:ℝ)*L x := by
  unfold L
  rw [Nat.cast_pow,Real.log_pow]

theorem Lmono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y :=
  Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem Lnonneg {x : ℕ} (hx : 0 < x) : 0 ≤ L x := Real.log_nonneg (by exact_mod_cast hx)

def weighted (a : ℕ) (u v w z : ℝ) : ℝ :=
    (flag a 3 : ℝ)*u + (flag a 5 : ℝ)*v + (flag a 13 : ℝ)*w + (flag a 19 : ℝ)*z

theorem L_A {m : ℕ} (q : Shape m) :
    L q.A = weighted q.A (L 3) (L 5) (L 13) (L 19) := by
  conv => lhs; rw [decompose q]
  unfold weighted
  rw [Lmul (by positivity) (by positivity), Lmul (by positivity) (by positivity),
      Lmul (by positivity) (by positivity), Lpow, Lpow, Lpow, Lpow]

theorem L_H (a : ℕ) : L (H a) = weighted a (L 2) (L 3) (L 7) (L 5) := by
  unfold H weighted
  rw [Lmul (by positivity) (by positivity), Lmul (by positivity) (by positivity),
      Lmul (by positivity) (by positivity), Lpow, Lpow, Lpow, Lpow]

theorem L_identity {m : ℕ} (q : Shape m) :
    L (Delta q) + 2*L q.s = L m + L 8 - L 3705 + 2*L q.A := by
  have ap := q.ap
  have tp := q.tp
  have sp := q.sp
  have gp : 0 < q.g := q.gcd_eq ▸ Nat.gcd_pos_of_pos_right _ (by decide)
  have ea := congrArg L q.level
  rw [Lmul gp ap] at ea
  have em := congrArg L q.split
  rw [Lmul (by positivity) (by positivity), Lmul gp tp, Lpow] at em
  norm_num at em
  unfold Delta
  rw [Lmul (by positivity) tp,Lmul (by decide) ap]
  linarith

end Pollock
