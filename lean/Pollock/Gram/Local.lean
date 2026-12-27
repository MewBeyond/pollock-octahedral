module

public import Pollock.Gram.Minor

/-! Approximation at arbitrary precision, and division at a ramified place. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
def Approx (A : G) (p n : ℤ) : Prop :=
  ∀ k : ℕ, ∃ s, A.q s ≡ n [ZMOD p^k]

def Local (A : G) (n : ℤ) : Prop := ∀ p ∈ ([2,3,5] : List ℤ), Approx A p n

def Regular (A : G) : Prop := ∀ n, 0 < n → Local A n → ∃ v, A.q v = n

def V.smul (k : ℤ) (s : V) : V := ⟨k*s.a,k*s.b,k*s.c⟩

theorem G.smul (A : G) (a : ℤ) (s : V) : A.q (s.smul a) = a^2*A.q s := by
  simp only [V.smul,G.q];ring

variable {A : G} {p q n k : ℤ} {s t : V}

theorem V.divisible (ha : p ∣ s.a) (hb : p ∣ s.b) (hc : p ∣ s.c) :
    ∃ t : V, s = t.smul p := by
  obtain ⟨i,h⟩ := ha
  obtain ⟨j,g⟩ := hb
  obtain ⟨k,f⟩ := hc
  exact ⟨⟨i,j,k⟩,by cases s; simp_all [V.smul]⟩

theorem Approx.cancel (h : Approx A p (q^2*n)) (co : IsCoprime q p) : Approx A p n := by
  intro k
  obtain ⟨u,v,e⟩ := (co.pow_right : IsCoprime q (p^k))
  obtain ⟨s,hs⟩ := h k
  have eq : u*q ≡ 1 [ZMOD p^k] := Int.modEq_iff_dvd.mpr ⟨v,by linarith⟩
  refine ⟨s.smul u,?_⟩
  rw [G.smul]
  apply (hs.mul_left _).trans
  rw [← mul_assoc,← mul_pow]
  simpa only [one_pow,one_mul] using (eq.pow 2).mul_right n

def Aniso (A : G) (p : ℤ) : Prop :=
  ∀ s, p^2 ∣ A.q s → p ∣ s.a ∧ p ∣ s.b ∧ p ∣ s.c

theorem Approx.divide (h : Approx A p (p^2*n)) (hp : 0 < p)
    (a : Aniso A p) : Approx A p n := by
  intro k
  obtain ⟨s,hs⟩ := h (2+k)
  rw [pow_add] at hs
  have e := hs.dvd
  have dv := (dvd_mul_right (p^2) (p^k)).trans e
  have ⟨ha,hb,hc⟩ := a s ((dvd_sub_right (dvd_mul_right (p^2) n)).mp dv)
  obtain ⟨t,rfl⟩ := V.divisible ha hb hc
  rw [G.smul,← mul_sub] at e
  obtain ⟨r,er⟩ := e
  rw [mul_assoc] at er
  exact ⟨t,Int.modEq_iff_dvd.mpr ⟨r,mul_left_cancel₀ (by positivity : p^2 ≠ 0) er⟩⟩

theorem Same.dvd (e : Same p s t) :
    (p ∣ s.a ↔ p ∣ t.a) ∧ (p ∣ s.b ↔ p ∣ t.b) ∧ (p ∣ s.c ↔ p ∣ t.c) := by
  simp only [Int.dvd_iff_emod_eq_zero,show s.a%p = _ from e.a,show s.b%p = _ from e.b,
    show s.c%p = _ from e.c,iff_self,and_self]

theorem Same.of_dvd (e : Same p s t) (dv : q ∣ p) : Same q s t :=
  ⟨e.a.of_dvd dv,e.b.of_dvd dv,e.c.of_dvd dv⟩

end Pollock.Gram
