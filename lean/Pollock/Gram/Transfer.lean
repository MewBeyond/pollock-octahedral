module

public import Pollock.Gram.Obstruction

/-! A finite certificate suffices for transfer of regularity. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
structure Route where
  k : ℤ
  d : ℤ
  forward : Map3
  back : List Map3
  m : ℤ
  sq : List ℤ
  val : List ℤ
  mult : List ℤ

def Route.Lane (r : Route) (B : G) (v : V) : Prop :=
  (∃ M ∈ r.back, M.Hit r.d v) ∨
  ∃ h ∈ r.mult, Block B r.d r.m h r.val v

instance (r : Route) (B : G) (v : V) : Decidable (r.Lane B v) := by
  unfold Route.Lane; infer_instance

def Route.Check (r : Route) (A B : G) : Prop :=
  0 < r.k ∧ 0 < r.d ∧ r.forward.Check B A 1 r.k ∧
  (∀ M ∈ r.back, M.Check A B r.k (r.d^2)) ∧
  Image A r.k r.m r.sq r.val ∧
  ∀ x y z : Fin r.d.toNat, r.Lane B ⟨x.val,y.val,z.val⟩

instance (r : Route) (A B : G) : Decidable (r.Check A B) := by
  unfold Route.Check; infer_instance

theorem transfer {A B : G} (reg : Regular B) (r : Route) (cert : r.Check A B) :
    Regular A := by
  obtain ⟨k,d,f,b,img,test⟩ := cert
  intro n hn loc
  obtain ⟨s,rep⟩ := reg _ (mul_pos k hn) (Map3.forward f loc)
  let i := res _ d s.a
  let j := res _ d s.b
  let l := res _ d s.c
  have e : Same r.d s ⟨i.val,j.val,l.val⟩ := ⟨res_eq d _,res_eq d _,res_eq d _⟩
  rcases test i j l with ⟨M,hm,hit⟩ | ⟨h,_,blk⟩
  · exact Map3.back (b _ hm) (Map3.hit hit e) rep k.ne' d.ne'
  · exact (blk.impossible e (img.contains loc) rep).elim

end Pollock.Gram
