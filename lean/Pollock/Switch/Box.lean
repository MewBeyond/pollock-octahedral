module

public import Pollock.Switch.Basic

/-! A four-dimensional pigeonhole argument with two prescribed residual coordinates. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
def Cube (p : ℕ) := Fin (p.sqrt+1) × Fin (p.sqrt+1) × Fin (p.sqrt+1) × Fin (p.sqrt+1)

variable {p : ℕ} {L : ℤ}

def point (u : Cube p) : W ℤ :=
  ⟨u.1.val,u.2.1.val,u.2.2.1.val,u.2.2.2.val⟩

theorem point_inj (u v : Cube p) (h : (point u).sub (point v) = W.zero) : u = v := by
  have hh := W.mk.inj h
  simp only [point,sub_eq_zero,Int.ofNat_inj,← Fin.ext_iff] at hh
  exact Prod.ext hh.1 (Prod.ext hh.2.1 (Prod.ext hh.2.2.1 hh.2.2.2))

theorem wt_pos (pos : 0 < L) (q : W ℤ) (h : q ≠ W.zero) : 0 < q.wt L := by
  by_contra! hn
  unfold W.wt at hn
  have e : q.c^2+q.d^2 = 0 := by
    by_contra ne
    have p : 0 < q.c^2+q.d^2 := lt_of_le_of_ne (by positivity) (Ne.symm ne)
    nlinarith [mul_pos pos p,sq_nonneg q.a,sq_nonneg q.b]
  rw [e,mul_zero] at hn
  apply h
  apply W.ext <;> change _ = (0:ℤ) <;>
    nlinarith [sq_nonneg q.a,sq_nonneg q.b,sq_nonneg q.c,sq_nonneg q.d]

theorem side (pr : p.Prime) (i j : Fin (p.sqrt+1)) :
    ((i.val:ℤ)-j.val)^2 < (p : ℤ) := by
  have m := Nat.sqrt_lt_self pr.one_lt
  have s : p.sqrt^2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' _) ?_
    intro e
    have h := pr.dvd_of_dvd_pow (dvd_of_eq e.symm)
    exact m.not_ge (Nat.le_of_dvd (Nat.sqrt_pos.mpr pr.pos) h)
  have bound : ((p.sqrt:ℤ))^2 < p := by exact_mod_cast s
  have a : (i.val:ℤ)-j.val ≤ p.sqrt := by omega
  have b : -(p.sqrt:ℤ) ≤ (i.val:ℤ)-j.val := by omega
  nlinarith

theorem box_bound (pr : p.Prime) (pos : 0 < L) (u v : Cube p) :
    ((point u).sub (point v)).wt L < (2+2*L)*p := by
  have e := add_lt_add (side pr u.2.2.1 v.2.2.1) (side pr u.2.2.2 v.2.2.2)
  simp only [W.wt,W.sub,point]
  linarith [side pr u.1 v.1,side pr u.2.1 v.2.1,mul_lt_mul_of_pos_left e pos]

theorem pairs (pr : p.Prime) (pos : 0 < L) (H : W (ZMod p)) :
    ∃ q : W ℤ, 0 < q.wt L ∧ q.wt L < (2+2*L)*p ∧
      (H.times (L : ZMod p) (q.red p)).a = 0 ∧ (H.times (L : ZMod p) (q.red p)).b = 0 := by
  let : Fact p.Prime := ⟨pr⟩
  let f (u : Cube p) :=
    let w := H.times (L : ZMod p) ((point u).red p)
    (w.a,w.b)
  let : Fintype (Cube p) := by unfold Cube;infer_instance
  have size : Fintype.card (ZMod p × ZMod p) < Fintype.card (Cube p) := by
    simp only [Cube,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    simpa only [Nat.succ_eq_add_one,mul_assoc] using
      Nat.mul_self_lt_mul_self (Nat.lt_succ_sqrt p)
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f size
  refine ⟨(point u).sub (point v),wt_pos pos _ (fun h => ne (point_inj u v h)),
    box_bound pr pos u v,?_⟩
  rw [W.red_sub,W.times_sub]
  exact ⟨sub_eq_zero.mpr (Prod.mk.inj e).1,sub_eq_zero.mpr (Prod.mk.inj e).2⟩

end Pollock.Switch
