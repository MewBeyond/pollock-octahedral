module

public import Pollock.Gram.Basic

/-! A binary minor as a ternary value on the exterior square. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
def V.cross (s t : V) : V :=
  ⟨s.b*t.c-s.c*t.b, s.c*t.a-s.a*t.c, s.a*t.b-s.b*t.a⟩

def G.adj (A : G) : G :=
  ⟨A.y*A.z-A.u^2,A.x*A.z-A.v^2,A.x*A.y-A.w^2,
    A.v*A.w-A.x*A.u,A.u*A.w-A.y*A.v,A.u*A.v-A.z*A.w⟩

theorem minor (A : G) (s t : V) :
    (A.b s t)^2 - A.q s * A.q t = -A.adj.q (s.cross t) := by
  simp only [G.adj,G.q,G.b,V.cross]
  ring

variable {p : ℤ} {A : G} {s t : V}

structure Same (p : ℤ) (s t : V) : Prop where
  a : s.a ≡ t.a [ZMOD p]
  b : s.b ≡ t.b [ZMOD p]
  c : s.c ≡ t.c [ZMOD p]

theorem Same.q (A : G) (e : Same p s t) : A.q s ≡ A.q t [ZMOD p] := by
  have h (n : ℤ) : n ≡ n [ZMOD p] := Int.ModEq.refl n
  exact ((((h _).mul (e.a.pow 2)).add ((h _).mul (e.b.pow 2))).add
    ((h _).mul (e.c.pow 2))).add ((h _).mul
      ((((h _).mul e.b).mul e.c |>.add (((h _).mul e.a).mul e.c)).add (((h _).mul e.a).mul e.b)))

def MinorTest (A : G) (p : ℤ) : Prop :=
  ∃ i j k : Fin p.toNat, NS p (-A.adj.q ⟨i.val,j.val,k.val⟩)

instance (A : G) (p : ℤ) : Decidable (MinorTest A p) := by unfold MinorTest;infer_instance

def res (p : ℤ) (hp : 0 < p) (x : ℤ) : Fin p.toNat :=
  ⟨(x%p).toNat,by have := Int.emod_lt_of_pos x hp;omega⟩

theorem res_eq (hp : 0 < p) (x : ℤ) : x ≡ (res p hp x).val [ZMOD p] := by
  unfold res Int.ModEq
  have := Int.emod_nonneg x hp.ne'
  simp [Int.toNat_of_nonneg this]

theorem G.mark_test (hp : 0 < p) (e : A.Mark p) : MinorTest A p := by
  obtain ⟨s,t,ns⟩ := e
  rw [minor] at ns
  let v := s.cross t
  refine ⟨res p hp v.a,res p hp v.b,res p hp v.c,?_⟩
  have eq : Same p v ⟨(res p hp v.a).val,(res p hp v.b).val,(res p hp v.c).val⟩ :=
    ⟨res_eq hp _,res_eq hp _,res_eq hp _⟩
  unfold NS at ns ⊢
  rw [← show _%p = _%p from (eq.q A.adj).neg]
  exact ns

end Pollock.Gram
