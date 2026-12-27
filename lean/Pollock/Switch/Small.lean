module

public import Pollock.Switch.Basic
public import Pollock.Gram.Minor

/-! Right multipliers for removing a small cofactor from an integral norm. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

structure Near (m : ℤ) (u v : W ℤ) : Prop where
  a : u.a ≡ v.a [ZMOD m]
  b : u.b ≡ v.b [ZMOD m]
  c : u.c ≡ v.c [ZMOD m]
  d : u.d ≡ v.d [ZMOD m]

variable {m L p : ℤ} {q r w : W ℤ}

theorem Near.right (h : Near m q r) (L : ℤ) (w : W ℤ) :
    Near m (q.times L w) (r.times L w) := by
  exact ⟨((h.a.mul_right _).sub (h.b.mul_right _)).sub
            (((h.c.mul_right _).add (h.d.mul_right _)).mul_left _),
         ((h.a.mul_right _).add (h.b.mul_right _)).add
            (((h.c.mul_right _).sub (h.d.mul_right _)).mul_left _),
         (((h.a.mul_right _).add (h.c.mul_right _)).add (h.d.mul_right _)).sub (h.b.mul_right _),
         (((h.a.mul_right _).add (h.d.mul_right _)).add (h.b.mul_right _)).sub (h.c.mul_right _)⟩

theorem Near.norm (h : Near m q r) (L : ℤ) :
    q.wt L ≡ r.wt L [ZMOD m] :=
  ((h.a.pow 2).add (h.b.pow 2)).add (((h.c.pow 2).add (h.d.pow 2)).mul_left L)

theorem twice {x y : ℤ} (h : x ≡ y [ZMOD m]) (ev : 2 ∣ m) :
    x^2 ≡ y^2 [ZMOD 2*m] := by
  obtain ⟨t,ht⟩ := h.dvd
  obtain ⟨s,rfl⟩ := ev
  exact Int.modEq_iff_dvd.mpr ⟨x*t+s*t^2,by rw [show y=x+2*s*t by linarith];ring⟩

theorem Near.doubled (h : Near m q r) (L : ℤ) (ev : 2 ∣ m) :
    q.wt L ≡ r.wt L [ZMOD 2*m] :=
  ((twice h.a ev).add (twice h.b ev)).add (((twice h.c ev).add (twice h.d ev)).mul_left L)

def Hit (m : ℤ) (v : W ℤ) : Prop :=
  m ∣ v.a ∧ m ∣ v.b ∧ m ∣ v.c ∧ m ∣ v.d

instance (m : ℤ) (v : W ℤ) : Decidable (Hit m v) := by unfold Hit;infer_instance

theorem Near.out (h : Near m q r) (hit : Hit m r) : ∃ t, q = W.scale m t := by
  obtain ⟨a,ha⟩ := dvd_sub_right hit.1 |>.mp h.a.dvd
  obtain ⟨b,hb⟩ := dvd_sub_right hit.2.1 |>.mp h.b.dvd
  obtain ⟨c,hc⟩ := dvd_sub_right hit.2.2.1 |>.mp h.c.dvd
  obtain ⟨d,hd⟩ := dvd_sub_right hit.2.2.2 |>.mp h.d.dvd
  exact ⟨⟨a,b,c,d⟩,W.ext ha hb hc hd⟩

def Test (L m : ℤ) (box : List (W ℤ)) : Prop :=
  (∀ w ∈ box, w.wt L = m) ∧
  ∀ a b c d : Fin m.toNat,
    let v : W ℤ := ⟨a.val,b.val,c.val,d.val⟩
    m ∣ v.wt L → (2 ∣ m → (v.wt L)%(2*m) = m%(2*m)) →
      ∃ w ∈ box, Hit m (v.times L w)

instance (L m : ℤ) (box : List (W ℤ)) : Decidable (Test L m box) := by
  unfold Test;infer_instance

def Drop (L m : ℤ) : Prop :=
  ∀ (p : ℤ) (q : W ℤ), Odd p → q.wt L = m*p →
    ∃ w t, w.wt L = m ∧ q.times L w = W.scale m t

theorem drop_of_test (hm : 0 < m) (box : List (W ℤ)) (h : Test L m box) : Drop L m := by
  intro p q op eq
  let a := res m hm q.a
  let b := res m hm q.b
  let c := res m hm q.c
  let d := res m hm q.d
  let v : W ℤ := ⟨a.val,b.val,c.val,d.val⟩
  have n : Near m q v := ⟨res_eq hm _,res_eq hm _,res_eq hm _,res_eq hm _⟩
  have e := n.norm L
  rw [eq] at e
  have h₁ : m ∣ v.wt L := (dvd_sub_left (dvd_mul_right m p)).mp e.dvd
  have h₂ (ev : 2 ∣ m) : v.wt L ≡ m [ZMOD 2*m] := by
    apply (n.doubled L ev).symm.trans
    obtain ⟨s,rfl⟩ := op
    rw [eq]
    exact Int.modEq_iff_dvd.mpr ⟨-s,by ring⟩
  obtain ⟨w,hw,hit⟩ := h.2 a b c d h₁ h₂
  obtain ⟨t,ht⟩ := (n.right L w).out hit
  exact ⟨w,t,h.1 _ hw,ht⟩

end Pollock.Switch
