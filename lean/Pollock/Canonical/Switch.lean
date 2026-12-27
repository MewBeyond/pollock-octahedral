module

public import Pollock.Canonical.Edge

/-! Characterize both components of an edge stabilizer using quaternion
    coordinates, including the converse at a switched edge. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Orbit.Split Hurwitz Edges Circuit Pollock.Lattice

variable {v : Place} {D : Base} {l : Edges.L v} {m : ℕ}

theorem edge_test (e : aligned D v l) (hm : v.p ∣ m) (r : Turn v.p)
    (n : Columns.red v (blockAt D v r) ≠ 0) :
    Columns.pair (blockAt D v r) l ↔ Edge.Vertex m r ∨ Edge.Switch m r := by
  rw [Columns.pair,Columns.at_source _ n,Columns.factor _ n,Edge.Vertex,Edge.Switch,
    and_iff_right hm,imp_iff_right hm]
  have det : (blockAt D v r).det = nrd r.a r.w := Data.determinant _ _ _
  apply or_congr
  · rw [det]
    exact and_congr_right fun u => fixes_line e r u
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have w := (swaps_line e r).mp ⟨(Columns.return_base _ _ a).mp c,b⟩
    exact ⟨w.1,w.2,by rwa [← det]⟩
  rintro ⟨a,b,c⟩
  rw [← det] at c
  have w := (swaps_line e r).mpr ⟨a,b⟩
  exact ⟨⟨c,w.2⟩,(Columns.return_base _ _ c).mpr w.1⟩

theorem simple_red {X : M ℤ_[v.p]} (t : ∃ z : ℤ_[v.p], IsUnit z ∧ X.det = v.p*z) :
    Columns.red v X ≠ 0 := by
  obtain ⟨z,hz,e⟩ := t
  intro h
  obtain ⟨Y,rfl⟩ := (Columns.zero _).mp h
  rw [Matrix.det_smul,Fintype.card_fin,sq,mul_assoc] at e
  have h := mul_left_cancel₀ (Nat.cast_ne_zero.mpr v.prime.ne_zero) e
  exact (hz.map PadicInt.toZMod).ne_zero (by rw [← h,map_mul,map_natCast,ZMod.natCast_self,zero_mul])

theorem unit_local {p : ℕ} [Fact p.Prime] : integralGroup p ≤ localGroup p := by
  rintro _ ⟨r,rfl,_⟩
  exact ⟨_,rfl⟩

theorem edge_local : localEdge (D v) l ≤ localGroup v.p := by
  intro x e
  rcases (show pairAt _ _ x from e) with ⟨h,_⟩|⟨h,_⟩
  · exact unit_local ((fixes_here _).mp h)
  rw [there,← inv_smul_eq_iff,← mul_smul,fixes_here] at h
  have t : (D v).send _ (j_det l) ∈ localGroup v.p := ⟨_,rfl⟩
  simpa only [mul_inv_cancel_left] using (localGroup v.p).mul_mem t (unit_local h)

theorem odd_test (e : aligned D v l) (hm : v.p ∣ m) (u : Rot v.p) :
    u ∈ localEdge (D v) l ↔
      ∃ r : Turn v.p, u = r.act ∧ (Edge.Vertex m r ∨ Edge.Switch m r) := by
  constructor
  · intro g
    obtain ⟨t,rfl⟩ := edge_local g
    have dt : (blockAt D v t).det ≠ 0 := by rw [blockAt,Data.determinant];exact t.nz
    obtain ⟨Y,k,a,b⟩ := regular_matrix (v := v) (D v) _ dt
    let r := (D v).asTurn Y k
    have h : r.act = t.act := b.trans (congrArg Turn.act ((D v).write_block t dt))
    have d : blockAt D v r = Y := (D v).read_block _ k
    refine ⟨r,h.symm,(edge_test e hm r (by rw [d];exact a)).mp ?_⟩
    rw [d,← at_edge _ _ k]
    exact h.symm ▸ g
  rintro ⟨r,rfl,h⟩
  have dt : (blockAt D v r).det ≠ 0 := by rw [blockAt,Data.determinant];exact r.nz
  have t : Columns.red v (blockAt D v r) ≠ 0 := by
    rcases h with a|a
    · exact unit_red (by rw [blockAt,Data.determinant];exact a.1)
    exact simple_red (by rw [blockAt,Data.determinant];exact a.2.2.2)
  have b : (D v).send _ dt = r.act := congrArg Turn.act ((D v).write_block r dt)
  rw [← b,at_edge _ _ dt,edge_test e hm r t]
  exact h

end Pollock.Canonical
