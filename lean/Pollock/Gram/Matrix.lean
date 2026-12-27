module

public import Pollock.Gram.Local

/-! Transfer by integral embeddings and finitely many rational isometries. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
structure Map3 where
  x : V
  y : V
  z : V

def Map3.run (M : Map3) (s : V) : V :=
  ⟨M.x.a*s.a+M.y.a*s.b+M.z.a*s.c,
   M.x.b*s.a+M.y.b*s.b+M.z.b*s.c,
   M.x.c*s.a+M.y.c*s.b+M.z.c*s.c⟩

def Map3.Check (M : Map3) (A B : G) (k l : ℤ) : Prop :=
  k*A.q M.x = l*B.x ∧ k*A.q M.y = l*B.y ∧ k*A.q M.z = l*B.z ∧
  k*A.b M.y M.z = l*B.u ∧ k*A.b M.x M.z = l*B.v ∧ k*A.b M.x M.y = l*B.w

instance (M : Map3) (A B : G) (k l : ℤ) : Decidable (M.Check A B k l) := by
  unfold Map3.Check;infer_instance

variable {A B : G} {M : Map3} {k l d n : ℤ} {s t : V}

theorem Map3.correct (e : M.Check A B k l) (s : V) :
    k*A.q (M.run s) = l*B.q s := by
  obtain ⟨x,y,z,u,v,w⟩ := e
  simp only [G.q,G.b,run] at *
  linear_combination s.a^2*x + s.b^2*y + s.c^2*z + (2*s.b*s.c)*u +
    (2*s.a*s.c)*v + (2*s.a*s.b)*w

theorem Map3.congr (M : Map3) (h : Same d s t) : Same d (M.run s) (M.run t) := by
  constructor <;> exact (((h.a.mul_left _).add (h.b.mul_left _)).add (h.c.mul_left _))

def Map3.Hit (M : Map3) (d : ℤ) (s : V) : Prop :=
  d ∣ (M.run s).a ∧ d ∣ (M.run s).b ∧ d ∣ (M.run s).c

instance (M : Map3) (d : ℤ) (s : V) : Decidable (M.Hit d s) := by
  unfold Map3.Hit;infer_instance

theorem Map3.hit (h : M.Hit d t) (e : Same d s t) : M.Hit d s := by
  have ⟨x,y,z⟩ := (M.congr e).dvd
  unfold Hit
  rwa [x,y,z]

theorem Map3.forward (h : M.Check B A 1 k) (u : Local A n) : Local B (k*n) := by
  intro p hp i
  obtain ⟨v,vn⟩ := u p hp i
  have e := M.correct h v
  rw [one_mul] at e
  exact ⟨M.run v,by rw [e];exact vn.mul_left _⟩

theorem Map3.back (h : M.Check A B k (d^2)) (e : M.Hit d s)
    (pn : B.q s = k*n) (kd : k ≠ 0) (dd : d ≠ 0) : ∃ t, A.q t = n := by
  obtain ⟨v,hv⟩ := V.divisible e.1 e.2.1 e.2.2
  have eq := M.correct h s
  rw [hv,G.smul,pn,← mul_assoc,← mul_assoc,mul_comm k (d^2)] at eq
  exact ⟨v,mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ dd) kd) eq⟩

end Pollock.Gram
