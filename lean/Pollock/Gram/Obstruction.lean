module

public import Pollock.Gram.Matrix
public import Pollock.Gram.Images

/-! Detecting a forbidden residue beyond the precision of the denominator. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
def Fixed (B : G) (d r : ℤ) (t : V) : Prop :=
  r ∣ d ∧ r ∣ 2*B.b t e₁ ∧ r ∣ 2*B.b t e₂ ∧ r ∣ 2*B.b t e₃

instance (B : G) (d r : ℤ) (t : V) : Decidable (Fixed B d r t) := by
  unfold Fixed;infer_instance

variable {A B : G} {n k d r m : ℤ} {s t : V} {sq val : List ℤ}

theorem Fixed.linear (h : Fixed B d r t) (v : V) : r ∣ 2*B.b t v := by
  obtain ⟨_,a,b,c⟩ := h
  convert dvd_add (dvd_add (a.mul_right v.a) (b.mul_right v.b)) (c.mul_right v.c) using 1
  simp only [G.b,e₁,e₂,e₃];ring

theorem Fixed.congr (h : Fixed B d r t) (u : Same d s t) :
    B.q s ≡ B.q t [ZMOD d*r] := by
  have ex : ∃ v : V, s = t.plus (v.smul d) := by
    obtain ⟨a,ha⟩ := u.a.symm.dvd
    obtain ⟨b,hb⟩ := u.b.symm.dvd
    obtain ⟨c,hc⟩ := u.c.symm.dvd
    refine ⟨⟨a,b,c⟩,?_⟩
    cases s
    simp only [V.plus,V.smul,V.mk.injEq] at *
    omega
  obtain ⟨v,rfl⟩ := ex
  have e : B.b t (v.smul d) = d*B.b t v := by simp only [G.b,V.smul];ring
  rw [G.polar,G.smul,e,Int.modEq_iff_dvd]
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := h.linear v
  exact ⟨-a*B.q v-b,by linear_combination -d*B.q v*ha - d*hb⟩

def Block (B : G) (d m r : ℤ) (val : List ℤ) (t : V) : Prop :=
  d*r ∣ m ∧ Fixed B d r t ∧
  ∀ y ∈ val, B.q t % (d*r) ≠ y % (d*r)

instance (B : G) (d m r : ℤ) (val : List ℤ) (t : V) : Decidable (Block B d m r val t) := by
  unfold Block;infer_instance

theorem Block.impossible (h : Block B d m r val t) (e : Same d s t)
    (mem : (k*n)%m ∈ val) (rep : B.q s = k*n) : False := by
  have w : k*n%m ≡ k*n [ZMOD m] := by unfold Int.ModEq;rw [Int.emod_emod]
  rw [← rep] at w mem
  exact h.2.2 _ mem ((h.2.1.congr e).symm.trans (w.of_dvd h.1).symm)

end Pollock.Gram
