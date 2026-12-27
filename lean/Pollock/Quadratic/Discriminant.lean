module

public import Pollock.Quadratic.Primitive
public import Pollock.Arithmetic

/-! The negative fundamental discriminants in the two torus models. -/
@[expose] public section
noncomputable section
namespace Pollock.Kronecker

variable {d D m b : ℕ}

def atLevel (hd : 0 < d) (he : 4*d = D) : DirichletCharacter ℂ D :=
  he ▸ symbol hd

theorem quadratic (hd : 0 < d) (he : 4*d = D) : atLevel hd he ^ 2 = 1 := by
  subst D
  exact (symbol_quad hd).sq_eq_one

theorem odd (hd : 0 < d) (he : 4*d = D) : (atLevel hd he).Odd := by
  subst D
  exact symbol_odd hd

theorem nonzero [NeZero D] (hd : 0 < d) (he : 4*d = D) :
    (atLevel hd he).LFunction 1 ≠ 0 := by
  subst D
  exact edge hd

theorem fundamental (hd : 0 < d) (he : 4*d = D) (sf : Squarefree d)
    (hm : d%4 = 1 ∨ d%4 = 2) : (atLevel hd he).IsPrimitive := by
  subst D
  exact full hd sf hm

theorem level_pos (q : Shape m) (hb : 0 < b) : 0 < b*q.A*q.t :=
  Nat.mul_pos (Nat.mul_pos hb q.ap) q.tp

theorem radical (q : Shape m) : Squarefree (q.A*q.t) ∧ Odd (q.A*q.t) := by
  have hd : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩
  have sf := Squarefree.squarefree_of_dvd hd (by decide +kernel : Squarefree (3705:ℕ))
  have a : Nat.Coprime 2 q.A := (Nat.Coprime.of_dvd_right hd (by decide : Nat.Coprime 2 3705))
  have h := (Nat.coprime_mul_iff_left.mp q.primeTo).1.symm
  obtain ⟨t,c⟩ := Nat.coprime_mul_iff_left.mp h
  exact ⟨(Nat.squarefree_mul c).mpr ⟨sf,q.squarefree⟩,
    Nat.coprime_two_left.mp (a.mul_right t)⟩

theorem twice (q : Shape m) :
    Squarefree (2*q.A*q.t) ∧ 2*q.A*q.t%4=2 := by
  obtain ⟨sf,ho⟩ := radical q
  rw [mul_assoc]
  refine ⟨(Nat.squarefree_mul (Nat.coprime_two_left.mpr ho)).mpr ⟨Nat.squarefree_two,sf⟩,?_⟩
  have := Nat.odd_iff.mp ho
  omega

def oddField (q : Shape m) : DirichletCharacter ℂ (Delta q) :=
  atLevel (level_pos q (by decide : 0 < 2)) (by unfold Delta;ring)

theorem oddField_primitive (q : Shape m) : (oddField q).IsPrimitive :=
  fundamental _ _ (twice q).1 (Or.inr (twice q).2)

theorem oddField_odd (q : Shape m) : (oddField q).Odd := odd _ _

theorem dyadic_level (q : Shape m) : 8 ∣ (oddField q).conductor ∧
    ¬ 16 ∣ (oddField q).conductor := by
  rw [show (oddField q).conductor = Delta q from oddField_primitive q,Delta,mul_assoc]
  refine ⟨dvd_mul_right _ _,?_⟩
  have ho := Nat.odd_iff.mp (radical q).2
  omega

end Pollock.Kronecker
