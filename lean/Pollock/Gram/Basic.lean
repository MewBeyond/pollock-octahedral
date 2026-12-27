module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Integral positive ternary lattices, with a binary minor specified at 3, 5 and 7. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

structure G where
  x : ℤ
  y : ℤ
  z : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  deriving DecidableEq

def e₁ : V := ⟨1,0,0⟩
def e₂ : V := ⟨0,1,0⟩
def e₃ : V := ⟨0,0,1⟩
def o : V := ⟨0,0,0⟩

def V.plus (s t : V) : V := ⟨s.a+t.a,s.b+t.b,s.c+t.c⟩

def G.q (A : G) (s : V) :=
  A.x*s.a^2 + A.y*s.b^2 + A.z*s.c^2 +
  2*(A.u*s.b*s.c + A.v*s.a*s.c + A.w*s.a*s.b)

def G.b (A : G) (s t : V) :=
  A.x*s.a*t.a + A.y*s.b*t.b + A.z*s.c*t.c +
  A.u*(s.b*t.c+s.c*t.b) + A.v*(s.a*t.c+s.c*t.a) + A.w*(s.a*t.b+s.b*t.a)

def G.det (A : G) := A.x*A.y*A.z+2*A.u*A.v*A.w-A.x*A.u^2-A.y*A.v^2-A.z*A.w^2

def G.tr (A : G) := A.x + A.y + A.z

def G.Pos (A : G) : Prop := ∀ s, s ≠ o → 0 < A.q s

def NS (p n : ℤ) : Prop :=
  (p≠7 ∧ (n%p=2 ∨ p=5 ∧ n%p=3)) ∨ (p=7 ∧ (n%p=3 ∨ n%p=5 ∨ n%p=6))

instance (p n : ℤ) : Decidable (NS p n) := by unfold NS;infer_instance

def G.Mark (A : G) (p : ℤ) : Prop :=
  ∃ s t : V, NS p ((A.b s t)^2 - A.q s * A.q t)

structure Good (d n : ℤ) (A : G) : Prop where
  pos : A.Pos
  det : A.det = d
  rep : ∃ s, A.q s = n
  mark : ∀ p : ℤ, (p=3 ∨ p=5 ∨ p=7) → p ∣ d → A.Mark p

variable {d n : ℤ} {A B : G}

theorem G.polar (A : G) (s t : V) :
    A.q (s.plus t) = A.q s + A.q t + 2*A.b s t := by
  unfold q b V.plus
  dsimp
  ring

theorem Good.change (h : Good d n A) (f : V → V)
    (fo : f o = o) (add : ∀ a b, f (a.plus b) = (f a).plus (f b))
    (hf : Function.Bijective f) (det : B.det = A.det)
    (q : ∀ s, B.q s = A.q (f s)) : Good d n B := by
  refine ⟨fun s hs => ?_,det.trans h.det,?_,?_⟩
  · rw [q]
    exact h.pos _ (fun e => hs (hf.1 (e.trans fo.symm)))
  · obtain ⟨s,hs⟩ := h.rep
    obtain ⟨t,rfl⟩ := hf.2 s
    exact ⟨t,(q t).trans hs⟩
  intro p hp pd
  obtain ⟨s,t,m⟩ := h.mark p hp pd
  obtain ⟨a,rfl⟩ := hf.2 s
  obtain ⟨b,rfl⟩ := hf.2 t
  have e := q (a.plus b)
  rw [G.polar,add,G.polar,q,q] at e
  exact ⟨a,b,by rw [q,q,show B.b a b = A.b (f a) (f b) by omega];exact m⟩

theorem G.Pos.diag (h : A.Pos) : 0 < A.x ∧ 0 < A.y ∧ 0 < A.z := by
  simpa [q,e₁,e₂,e₃] using And.intro (h e₁ (by decide))
    (And.intro (h e₂ (by decide)) (h e₃ (by decide)))

def G.s₁ (A : G) : G := ⟨A.y,A.x,A.z,A.v,A.u,A.w⟩
def G.s₂ (A : G) : G := ⟨A.x,A.z,A.y,A.u,A.w,A.v⟩
def V.s₁ (s : V) : V := ⟨s.b,s.a,s.c⟩
def V.s₂ (s : V) : V := ⟨s.a,s.c,s.b⟩

theorem Good.swap₁ (h : Good d n A) : Good d n A.s₁ := by
  apply h.change V.s₁ rfl (by intros;rfl) (Function.Involutive.bijective (fun _ => rfl))
  · unfold G.det G.s₁; dsimp; ring
  intro s
  unfold G.q G.s₁ V.s₁; dsimp; ring

theorem Good.swap₂ (h : Good d n A) : Good d n A.s₂ := by
  apply h.change V.s₂ rfl (by intros;rfl) (Function.Involutive.bijective (fun _ => rfl))
  · unfold G.det G.s₂; dsimp; ring
  intro s
  unfold G.q G.s₂ V.s₂; dsimp; ring

def G.shift (A : G) (i j : ℤ) : G :=
  ⟨A.x,A.y,A.q ⟨i,j,1⟩,A.u + A.w*i + A.y*j,A.v + A.x*i + A.w*j,A.w⟩

def V.shift (i j : ℤ) (s : V) : V := ⟨s.a+i*s.c,s.b+j*s.c,s.c⟩

theorem inverse_shift (i j : ℤ) : Function.LeftInverse (V.shift (-i) (-j)) (V.shift i j) := by
  intro s
  simp [V.shift]

theorem Good.shift (h : Good d n A) (i j : ℤ) : Good d n (A.shift i j) := by
  have ri : Function.RightInverse (V.shift (-i) (-j)) (V.shift i j) := by
    unfold Function.RightInverse
    simpa only [neg_neg] using inverse_shift (-i) (-j)
  apply h.change (V.shift i j) (by simp [V.shift,o]) _ ⟨(inverse_shift i j).injective,ri.surjective⟩
  · unfold G.det G.shift G.q; dsimp; ring
  · intro s; unfold G.shift G.q V.shift; dsimp; ring
  · intro a b; simp [V.shift,V.plus];constructor <;> ring

end Pollock.Gram
