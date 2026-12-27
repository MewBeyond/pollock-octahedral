module

public import Pollock.Circuit.Residue
public import Pollock.Edges.Endpoints

/-! Edge tests for a representative of norm kP². The exceptional
    prime P is away from every edge. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Lattice

variable {A P k : ℕ} {q : Element}

structure Scale (A P k : ℕ) (q : Element) : Prop where
  ha : A ∣ 3705
  hk : k ∣ 2*A
  hp : P.Coprime (2*A)
  eq : size q = k * P^2

namespace Scale
variable (s : Scale A P k q)
include s

theorem sf : Squarefree k := Squarefree.squarefree_of_dvd s.hk (squarefree_level s.ha)

theorem away {v : Place} (hd : v.p ∣ A) : v.p.Coprime P :=
  s.hp.symm.of_dvd_left (dvd_mul_of_dvd_right hd _)

theorem exactly {v : Place} (hd : v.p ∣ A) : v.p ∣ size q ↔ v.p ∣ k := by
  rw [s.eq]
  exact ⟨(s.away hd).pow_right 2 |>.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem once {v : Place} (hd : v.p ∣ A) : ¬v.p*v.p ∣ size q := by
  rw [s.eq,← sq]
  intro h
  have e := ((s.away hd).pow 2 2).dvd_of_dvd_mul_right h
  rw [sq] at e
  exact Nat.squarefree_iff_prime_squarefree.mp s.sf _ v.prime e

theorem nonzero (D : Base) {v : Place} (hd : v.p ∣ A) :
    Columns.red v (mat D q v) ≠ 0 := by
  rw [Columns.mod_mat]
  intro h
  have e := image_injective _ _ h
  exact s.once hd (size_common _ (by simpa [Common,ZMod.intCast_zmod_eq_zero_iff_dvd] using e))

end Scale

def checks (k : ℕ) (q : Element) (v : Place) : Prop :=
  if v.p ∣ k then (v.p:ℤ) ∣ tr q ∧ (v.p:ℤ) ∣ di (vector q) ∧
    (v.p:ℤ) ∣ dj (vector q) ∧ (v.p:ℤ) ∣ dk (vector q)
  else (v.p ∣ 494 → (v.p:ℤ) ∣ di (vector q)) ∧
    (v.p ∣ 390 → (v.p:ℤ) ∣ dj (vector q)) ∧ (v.p ∣ 285 → (v.p:ℤ) ∣ dk (vector q))

theorem local_test (s : Scale A P k q) {v : Place} (hd : v.p ∣ A)
    {D : Base} {l : Edges.L v} (a : aligned D v l) :
    Columns.pair (mat D q v) l ↔ checks k q v := by
  have n := s.nonzero D hd
  rw [Columns.pair,Columns.at_source _ n,Columns.factor _ n,Columns.mod_mat,Edges.unit,
    stable_iff _ _ _ a,ordinary s.ha hd]
  have g : (∃ z : ℤ_[v.p], IsUnit z ∧ (mat D q v).det = v.p*z) ↔ v.p ∣ k := by
    rw [mat,image_det,simple,s.exactly hd,and_iff_left (s.once hd)]
  by_cases h : v.p ∣ k
  · rw [checks,ite_eq_left h,s.exactly hd,show (¬v.p ∣ k) = False by simp [h],false_and,false_or]
    have ex := (g.mpr h)
    rw [and_iff_right ex,Columns.return_base _ l ex,Columns.mod_mat,and_comm,
      swap_iff _ _ _ a,on_axis s.ha hd]
  rw [checks,ite_eq_right h,s.exactly hd,g]
  simp [h]

def byEdges (D : Base) (t : Tuples A) (q : Element) :=
  allLines t (fun v => Columns.pair (mat D q v))

theorem tuple_test (s : Scale A P k q) {D : Base} {t : Tuples A} (a : allLines t (aligned D)) :
    byEdges D t q ↔ ∀ v : Place, v.p ∣ A → checks k q v := by
  constructor
  · intro h v hd
    have both : allLines t (fun w l => aligned D w l ∧ Columns.pair (mat D q w) l) :=
      ⟨fun i => ⟨a.1 i,h.1 i⟩,fun i => ⟨a.2.1 i,h.2.1 i⟩,fun i => ⟨a.2.2.1 i,h.2.2.1 i⟩,
        fun i => ⟨a.2.2.2 i,h.2.2.2 i⟩⟩
    obtain ⟨l,hl,he⟩ := active s.ha both v hd
    exact (local_test s hd hl).mp he
  intro h
  have f (v : Place) (i : Fin (flag A v.p)) (l : Edges.L v) (h₁ : aligned D v l) :
      Columns.pair (mat D q v) l := by
    have hd : v.p ∣ A := by
      by_contra e
      have := i.isLt
      simp [flag,e] at this
    exact (local_test s hd h₁).mpr (h _ hd)
  exact ⟨fun i => f _ i _ (a.1 i),fun i => f _ i _ (a.2.1 i),
    fun i => f _ i _ (a.2.2.1 i),fun i => f _ i _ (a.2.2.2 i)⟩

end Pollock.Circuit
