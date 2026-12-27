module

public import Pollock.Companion.Cells

/-! Semantics of the pruning certificate. No constructor represents an
    unresolved cutoff. Fixing a state at five permits different successful
    subdivisions for different bits of the same machine word. -/
@[expose] public section
namespace Pollock.Companion

structure Trial where
  f : Triple
  v : ℕ
  w : ℕ
  q : ℕ
  j : ℕ
  l : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure Hit (pool : List Triple) (T : Trial) (Y Z side A : ℕ) (F : Five) (a b c n m l : ℕ) : Prop where
  corners : Corners T.f Y Z side T.v T.w T.q T.j
  digits : T.a < 2^T.l ∧ T.b < 3^T.k ∧ T.c < 5
  caps : T.l ≤ 8 ∧ T.k ≤ 5
  shifts : 2^T.l ∣ 2*T.v ∧ 2^T.l ∣ 2*T.w ∧ 2^T.l ∣ T.w^2
  even : 2 ∣ T.j
  two : T.j*A ≡ 2*T.f.U*T.q+12*T.q*T.a [MOD 4*2^T.l]
  three : Packet T.f T.v T.q T.j T.k T.b a b c n m l
  five : F.test T.f T.v T.q T.j T.c
  same : Common pool T.f T.l T.k T.a T.b T.c

/-- A certificate can rotate, split one coordinate into all three children,
    or exhibit a single hit. Splitting each coordinate once implements a
    simultaneous 27-way split. -/
inductive Tree (pool : List Triple) (Y Z side A : ℕ) (F : Five) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop {a b c n m l : ℕ} (T : Trial) (h : Hit pool T Y Z side A F a b c n m l) :
      Tree pool Y Z side A F a b c n m l
  | turn {a b c n m l : ℕ} (h : Tree pool Y Z side A F b c a m l n) :
      Tree pool Y Z side A F a b c n m l
  | split {a b c n m l : ℕ}
      (h : ∀ i : Fin 3, Tree pool Y Z side A F (a+3^n*i.val) b c (n+1) m l) :
      Tree pool Y Z side A F a b c n m l

def Found (pool : List Triple) (y z s X e : ℕ) : Prop :=
  ∃ (f : Triple) (v w q j l k a b c : ℕ), Box f y z v w q j ∧
    a < 2^l ∧ b < 3^k ∧ c < 5 ∧ Digits f v w q j s X e l k a b c ∧
      Common pool f l k a b c

structure State (A : ℕ) (F : Five) (s X e : ℕ) (u : ℤ_[3]) : Prop where
  inv : (↑(R*s:ℕ):ℤ_[3])*u = 1
  derivative : 6*X^2+1 ≡ A [MOD 512]
  fifth : ∀ (f : Triple) (v w q j c : ℕ), v*w = R → F.test f v q j c →
    left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*c) [MOD 5]

variable {Y Z side A : ℕ} {F : Five} {s X e i j a b c n m l : ℕ} {u : ℤ_[3]}

variable {pool : List Triple}

theorem Hit.sound {T : Trial} {x y z : ℤ_[3]} (h : Hit pool T Y Z side A F a b c n m l)
    (hi : Y ≤ i) (hi' : i < Y+side) (hj : Z ≤ j) (hj' : j < Z+side)
    (state : State A F s X e u)
    (roots : RootData (-8*e*u^2) (X*u) (u^2) x y z)
    (hx : Agree n x a) (hy : Agree m y b) (hz : Agree l z c) :
    Found pool i j s X e := by
  have d : 2*2^T.l ∣ 512 := by
    rw [show 512 = 2*2^8 by decide]
    exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ h.caps.1)
  refine ⟨T.f,T.v,T.w,T.q,T.j,T.l,T.k,T.a,T.b,T.c,h.corners.cell hi hi' hj hj',
    h.digits.1,h.digits.2.1,h.digits.2.2,⟨h.caps,?_,?_,?_⟩,h.same⟩
  · exact shifted h.even h.shifts (state.derivative.of_dvd d) h.two
  · exact h.three.digit u state.inv h.corners.split roots hx hy hz
  · exact state.fifth _ _ _ _ _ _ h.corners.split h.five

theorem Tree.sound (tree : Tree pool Y Z side A F a b c n m l)
    (hi : Y ≤ i) (hi' : i < Y+side) (hj : Z ≤ j) (hj' : j < Z+side)
    (state : State A F s X e u) {x y z : ℤ_[3]}
    (roots : RootData (-8*e*u^2) (X*u) (u^2) x y z)
    (hx : Agree n x a) (hy : Agree m y b) (hz : Agree l z c) :
    Found pool i j s X e := by
  induction tree generalizing x y z with
  | stop T h => exact h.sound hi hi' hj hj' state roots hx hy hz
  | turn _ ih => exact ih roots.turn hy hz hx
  | split _ ih =>
    obtain ⟨d,hd⟩ := next_digit hx
    exact ih d roots hd hy hz

end Pollock.Companion
