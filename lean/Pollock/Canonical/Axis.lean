module

public import Pollock.Canonical.Null

/-! Existence of the marked lines and the two residue tests for
    arbitrary local quaternions. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Orbit.Split Hurwitz Edges Circuit Pollock.Lattice

theorem block_zero {F : Type*} [Field F] (D : Data F) (v w : V F) (a : F) :
    (∃ c : F, D.block a v = c • D.block 0 w) ↔ a = 0 ∧ ∃ c : F, v = scale c w := by
  constructor
  · rintro ⟨c,t⟩
    rw [smul_block,mul_zero] at t
    have h := congrArg D.scalar t
    have g := congrArg D.vector t
    rw [Data.scale_scalar,Data.scale_scalar] at h
    rw [Data.scale_vector,Data.scale_vector] at g
    exact ⟨h,c,g⟩
  rintro ⟨rfl,c,rfl⟩
  exact ⟨c,by rw [smul_block,mul_zero]⟩

theorem norm_product {F : Type*} [Field F] (D : Data F) (r : F) (w : V F) :
    D.block r (scale (-1) w) * D.block r w = nrd r w • 1 := by
  rw [D.prod]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nrd,sqn,Data.block,dot,scale] <;> ring

variable {v : Place} {D : Base} {l : Edges.L v}

theorem choose_line (D : Base) (v : Place) (h : v.p ∣ 7410) :
    ∃ l : Edges.L v, aligned D v l := by
  let F := reduce PadicInt.toZMod (D v)
  have det : (baseAxis D v).det = 0 := by
    rw [baseAxis,Data.determinant,nrd,(direction h).2.1];ring
  obtain ⟨l,k⟩ := (singular _).mpr det
  refine ⟨l,?_,k,(nilpotent _ _ k).mpr ?_⟩
  · intro g
    have t := congrArg F.vector g
    change F.vector (F.block _ _) = F.vector 0 at t
    rw [F.scale_vector] at t
    have u := (direction h).1
    rw [t] at u
    simp [Data.vector,coord] at u
  rw [baseAxis,block_trace,mul_zero]

def blockAt (D : Base) (v : Place) (r : Turn v.p) := (D v).block r.a r.w

theorem red_turn (D : Base) (v : Place) (r : Turn v.p) :
    Columns.red v (blockAt D v r) =
    (reduce PadicInt.toZMod (D v)).block (PadicInt.toZMod r.a) (modp r.w) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Columns.red,blockAt,Data.block,modp,reduce]

theorem fixes_line (h : aligned D v l) (r : Turn v.p) (n : IsUnit (nrd r.a r.w)) :
    stable (Columns.red v (blockAt D v r)) l ↔
      inLine v.p (turn (PadicInt.toZMod r.a) (modp r.w) (lineVector v.p)) := by
  have e : nrd (PadicInt.toZMod r.a) (modp r.w) ≠ 0 := by
    simpa [nrd,sqn,modp] using (n.map PadicInt.toZMod).ne_zero
  let F := reduce PadicInt.toZMod (D v)
  have t := preserves_iff h _ _ _ e (norm_product F _ _) (by
    rw [baseAxis,Data.conjugate,block_trace,mul_zero])
  rw [red_turn,t,baseAxis,Data.conjugate,block_zero]
  exact and_iff_right rfl

theorem swaps_line (h : aligned D v l) (r : Turn v.p) :
    kills (Columns.red v (blockAt D v r)) l ∧ lands (Columns.red v (blockAt D v r)) l ↔
    (v.p:ℤ_[v.p]) ∣ r.a ∧ inLine v.p (modp r.w) := by
  rw [Axis.proportional h,red_turn,baseAxis,block_zero,reduced_zero]
  rfl

end Pollock.Canonical
