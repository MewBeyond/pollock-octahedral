module

public import Pollock.Switch.Obtain
public import Pollock.Switch.Coefficients

/-! Switching the residue of a coordinate while keeping the ternary value fixed. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
variable {L n x y z : ℤ}

theorem flip {a p : ℤ} (h : L=1 ∨ L=2) (r : p%8=7)
    (e : p*a ≡ 2*L [ZMOD 4*L]) : a%(4*L)=2*L := by
  have d : 4*L ∣ (8:ℤ) := by rcases h with rfl|rfl <;> decide
  have f := (((show p ≡ 7 [ZMOD 8] from r).mul_right a).of_dvd d).symm.trans e
  unfold Int.ModEq at f
  rcases h with rfl|rfl <;> omega

theorem Turn.second (t : Turn L x y z n) (r : t.p%8=7) (hL : L=1 ∨ L=2)
    (a : Odd x) (b : 2*L ∣ y) (c : 2 ∣ z) :
    (t.j-y)%(4*L)=2*L := by
  have rp : (t.p:ℤ)%8=7 := by omega
  have d := (binary_residue (q:=t.q) hL (by rw [t.norm];exact rp)).1
  obtain ⟨s,hs⟩ := d.dvd
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨w,hw⟩ := c
  apply flip hL rp
  rw [mul_sub,← t.eqY,← t.norm,Int.modEq_iff_dvd]
  let q := t.q
  refine ⟨x*s-u+(q.b^2+L*q.c^2)*v-(q.a*q.c+q.b*q.d)*w,?_⟩
  simp only [q,Y,W.wt]
  linear_combination x*hs - 2*L*hu + 2*(t.q.b^2+L*t.q.c^2)*hv -
    2*L*(t.q.a*t.q.c+t.q.b*t.q.d)*hw

theorem Turn.third (t : Turn 1 x y z n) (r : t.p%8=7)
    (a : Odd x) (b : 2 ∣ y) (c : 2 ∣ z) : (t.k-z)%4=2 := by
  have rp : (t.p:ℤ)%8=7 := by omega
  have d := (binary_residue (q:=t.q) (L:=1) (Or.inl rfl) (by rw [t.norm];exact rp)).2 rfl
  obtain ⟨s,hs⟩ := d.dvd
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨w,hw⟩ := c
  apply flip (L:=1) (Or.inl rfl) rp
  rw [mul_sub,← t.eqZ,← t.norm,Int.modEq_iff_dvd]
  let q := t.q
  refine ⟨x*s-u-(q.b*q.d-q.a*q.c)*v+(q.c^2+q.d^2)*w,?_⟩
  simp only [q,Z,W.wt]
  linear_combination x*hs - 2*hu - 2*(t.q.b*t.q.d-t.q.a*t.q.c)*hv +
    2*(t.q.c^2+t.q.d^2)*hw

theorem Turn.even_last (t : Turn L x y z n) (r : Odd t.p) (c : 2 ∣ z) :
    2 ∣ t.k := by
  obtain ⟨u,hu⟩ := c
  have h : 2 ∣ (t.p:ℤ)*t.k := by
    rw [← t.eqZ]
    let q := t.q
    refine ⟨(q.a*q.d+q.b*q.c)*x+(q.b*q.d-q.a*q.c)*y+
      (q.a^2+q.b^2-L*(q.c^2+q.d^2))*u,?_⟩
    simp only [q,Z,hu];ring
  have e := (show (t.p:ℤ) ≡ 1 [ZMOD 2] by
    unfold Int.ModEq;have := Nat.odd_iff.mp r;omega).mul_right t.k
  rw [one_mul] at e
  exact (dvd_sub_left h).mp e.dvd

theorem Turn.six (t : Turn 3 x y z n) (r : t.p%12=5) (a : 3 ∣ x) (b : 2 ∣ y) :
    6 ∣ t.j := by
  have d := ternary_residue (q:=t.q) (by rw [t.norm];omega)
  obtain ⟨s,hs⟩ := d
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  have h : 6 ∣ (t.p:ℤ)*t.j := by
    rw [← t.eqY]
    let q := t.q
    refine ⟨(3*q.c*q.d-q.a*q.b)*u+(s+q.d^2-q.c^2)*v+(q.a*q.c+q.b*q.d)*z,?_⟩
    simp only [q,Y,hu,hv,hs];ring
  have e := (show (t.p:ℤ) ≡ 5 [ZMOD 6] by unfold Int.ModEq;omega).mul_right t.j
  have := (dvd_sub_left h).mp e.dvd
  omega

end Pollock.Switch
