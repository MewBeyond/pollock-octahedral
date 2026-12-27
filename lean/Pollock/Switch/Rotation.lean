module

public import Pollock.Switch.Basic

/-! The conjugation formulas and their integral denominators. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
section
variable {R : Type} [CommRing R] (L x y z u : R) (q : W R)

def vec : W R := ⟨-u,L*z,x,y⟩

def X :=
  (q.a^2-q.b^2+L*(q.c^2-q.d^2))*x + 2*(q.a*q.b+L*q.c*q.d)*y +
    2*L*(q.b*q.c-q.a*q.d)*z

def Y :=
  2*(L*q.c*q.d-q.a*q.b)*x + (q.a^2-q.b^2+L*(q.d^2-q.c^2))*y +
    2*L*(q.a*q.c+q.b*q.d)*z

def Z :=
  2*(q.a*q.d+q.b*q.c)*x + 2*(q.b*q.d-q.a*q.c)*y +
    (q.a^2+q.b^2-L*(q.c^2+q.d^2))*z

theorem sandwich :
    q.bar.times L ((vec L x y z u).times L q) =
    vec L (X L x y z q) (Y L x y z q) (Z L x y z q) (u*q.wt L) := by
  ext <;> simp only [vec,W.bar,W.times,W.wt,X,Y,Z] <;> ring

theorem rotation_norm :
    (X L x y z q)^2 + (Y L x y z q)^2 + L*(Z L x y z q)^2 =
    (q.wt L)^2 * (x^2+y^2+L*z^2) := by
  simp only [X,Y,Z,W.wt];ring

end

variable {L x y z : ℤ} {p : ℕ} {q : W ℤ}

theorem integral (pr : p.Prime) (ne : (L:ZMod p) ≠ 0) (u : ZMod p)
    (e : (vec (L:ZMod p) x y z u).times (L:ZMod p) (q.red p) = W.zero) :
    (p:ℤ) ∣ X L x y z q ∧ (p:ℤ) ∣ Y L x y z q ∧ (p:ℤ) ∣ Z L x y z q := by
  let : Fact p.Prime := ⟨pr⟩
  have h := sandwich (L:ZMod p) x y z u (q.red p)
  rw [e,W.times_zero] at h
  have a := (W.mk.inj h.symm).2
  have b := (mul_eq_zero.mp a.1).resolve_left ne
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [X,Y,Z,W.red,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    using And.intro a.2.1 (And.intro a.2.2 b)

structure Turn (L x y z n : ℤ) where
  p : ℕ
  q : W ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  norm : q.wt L = p
  eqX : X L x y z q = p*i
  eqY : Y L x y z q = p*j
  eqZ : Z L x y z q = p*k
  rep : i^2+j^2+L*k^2=n

theorem rotate (pr : p.Prime) (ne : (L:ZMod p) ≠ 0) (u : ZMod p)
    (e : (vec (L:ZMod p) x y z u).times (L:ZMod p) (q.red p) = W.zero)
    (eq : q.wt L = p) :
    ∃ t : Turn L x y z (x^2+y^2+L*z^2), t.p = p := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,c,hc⟩ := integral pr ne u e
  refine ⟨⟨p,q,a,b,c,eq,ha,hb,hc,?_⟩,rfl⟩
  have g := rotation_norm L x y z q
  rw [eq,ha,hb,hc] at g
  have pn := pr.pos
  apply mul_left_cancel₀ (by positivity : (p:ℤ)^2 ≠ 0)
  linear_combination g

end Pollock.Switch
