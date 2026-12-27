module

public import Pollock.Gram.Transfer

/-! Separate the residue 1 modulo 8 from ordinary transfer certificates. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

def One (A : G) : Prop := ∀ n, 0 < n → n%8=1 → Local A n → ∃ v, A.q v=n

def Special (B : G) (r : Route) (t : V) : Prop :=
  r.d*(8*r.k/r.d)=8*r.k ∧ Fixed B r.d (8*r.k/r.d) t ∧
    (B.q t)%(8*r.k) = r.k%(8*r.k)

instance (B : G) (r : Route) (t : V) : Decidable (Special B r t) := by
  unfold Special;infer_instance

def Branch (r : Route) (A B : G) : Prop :=
  0 < r.k ∧ 0 < r.d ∧ r.forward.Check B A 1 r.k ∧
  (∀ M ∈ r.back, M.Check A B r.k (r.d^2)) ∧
  Image A r.k r.m r.sq r.val ∧
  ∀ x y z : Fin r.d.toNat,
    let v : V := ⟨x.val,y.val,z.val⟩
    Special B r v ∨ r.Lane B v

instance (r : Route) (A B : G) : Decidable (Branch r A B) := by
  unfold Branch;infer_instance

theorem special_residue {B : G} {r : Route} {s t : V} {n : ℤ}
    (k : 0 < r.k) (h : Special B r t) (e : Same r.d s t) (rep : B.q s = r.k*n) :
    n%8=1 := by
  have eq := h.2.1.congr e
  rw [h.1,rep] at eq
  have a : (r.k*n) ≡ r.k [ZMOD 8*r.k] := eq.trans h.2.2
  obtain ⟨z,hz⟩ := a.dvd
  have b : r.k*(1-n) = r.k*(8*z) := by linarith
  have c := mul_left_cancel₀ k.ne' b
  omega

theorem transfer_split {A B : G} (reg : Regular B) (w : One A)
    (r : Route) (cert : Branch r A B) : Regular A := by
  obtain ⟨k,d,f,b,img,test⟩ := cert
  intro n hn loc
  obtain ⟨s,rep⟩ := reg _ (mul_pos k hn) (Map3.forward f loc)
  let i := res _ d s.a
  let j := res _ d s.b
  let l := res _ d s.c
  have e : Same r.d s ⟨i.val,j.val,l.val⟩ := ⟨res_eq d _,res_eq d _,res_eq d _⟩
  rcases test i j l with h | ⟨M,hm,hit⟩ | ⟨h,_,blk⟩
  · exact w n hn (special_residue k h e rep) loc
  · exact Map3.back (b _ hm) (Map3.hit hit e) rep k.ne' d.ne'
  · exact (blk.impossible e (img.contains loc) rep).elim

end Pollock.Switch
