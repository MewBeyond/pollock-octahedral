module

public import Pollock.Switch.Small

/-! Residual coefficients for the rotations at 2 and 3. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram
variable {q : W ℤ} {L : ℤ}

theorem reduce_four (q : W ℤ) (m : ℤ) (hm : 0 < m) :
    ∃ a b c d : Fin m.toNat, Near m q ⟨a.val,b.val,c.val,d.val⟩ :=
  ⟨res m hm q.a,res m hm q.b,res m hm q.c,res m hm q.d,
    res_eq hm _,res_eq hm _,res_eq hm _,res_eq hm _⟩

theorem binary_residue (hL : L=1 ∨ L=2) (h : (q.wt L)%8 = 7) :
    2*(L*q.c*q.d-q.a*q.b) ≡ 2*L [ZMOD 4*L] ∧
    (L=1 → 2*(q.a*q.d+q.b*q.c) ≡ 2 [ZMOD 4]) := by
  have test : ∀ i j k l : Fin 4,
      let r : W ℤ := ⟨i.val,j.val,k.val,l.val⟩
      (r.wt L)%8=7 →
      (L*r.c*r.d-r.a*r.b)%(2*L)=L%(2*L) ∧ (L=1 → (r.a*r.d+r.b*r.c)%2=1%2) := by
    rcases hL with rfl|rfl <;> decide +kernel
  obtain ⟨a,b,c,d,s⟩ := reduce_four q 4 (by decide)
  have f := s.doubled L (by decide)
  have g := test a b c d (f.symm.trans (show q.wt L ≡ 7 [ZMOD 8] from h))
  have i : 2*L ∣ (4:ℤ) := by rcases hL with rfl|rfl <;> decide
  have e : L*q.c*q.d-q.a*q.b ≡ L [ZMOD 2*L] :=
    ((((s.c.mul_left L).mul s.d).sub (s.a.mul s.b)).of_dvd i).trans g.1
  constructor
  · obtain ⟨u,hu⟩ := e.dvd
    exact Int.modEq_iff_dvd.mpr ⟨u,by linarith⟩
  intro aL
  have y : q.a*q.d+q.b*q.c ≡ 1 [ZMOD 2] :=
    (((s.a.mul s.d).add (s.b.mul s.c)).of_dvd (by decide : (2:ℤ) ∣ 4)).trans (g.2 aL)
  obtain ⟨u,hu⟩ := y.dvd
  exact Int.modEq_iff_dvd.mpr ⟨u,by linarith⟩

theorem ternary_residue (h : (q.wt 3)%3 = 2) : 3 ∣ q.a^2-q.b^2 := by
  have test : ∀ i j k l : Fin 3,
      let r : W ℤ := ⟨i.val,j.val,k.val,l.val⟩
      (r.wt 3)%3=2 → 3 ∣ r.a^2-r.b^2 := by decide +kernel
  obtain ⟨a,b,c,d,s⟩ := reduce_four q 3 (by decide)
  have g := test a b c d ((s.norm 3).symm.trans (show q.wt 3 ≡ 2 [ZMOD 3] from h))
  exact (dvd_sub_right g).mp ((s.a.pow 2).sub (s.b.pow 2)).dvd

end Pollock.Switch
