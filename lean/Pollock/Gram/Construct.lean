module

public import Mathlib.RingTheory.Int.Basic
public import Pollock.Gram.Catalogue

/-! Constructing a marked positive lattice of prescribed determinant and norm. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
variable {p x y g h m a b c : ℤ}

theorem NS.of_mod (eq : x ≡ y [ZMOD p]) (ns : NS p x) : NS p y := by
  unfold NS at ns ⊢
  rw [← show x%p = y%p from eq]
  exact ns

theorem NS.square_iff (hp : p=3 ∨ p=5 ∨ p=7) :
    NS p (x*y^2) ↔ NS p x ∧ ¬p ∣ y := by
  have aux : ∀ r s : Fin p.toNat,
      NS p ((r.val:ℤ)*(s.val:ℤ)^2) ↔ NS p r.val ∧ ¬p ∣ (s.val:ℤ) := by
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  have z : 0 < p := by omega
  have e := res_eq z x
  have f := res_eq z y
  have d : p ∣ y ↔ p ∣ ((res p z y).val:ℤ) := by
    simp only [Int.dvd_iff_emod_eq_zero,show y%p = _ from f]
  rw [d,← show NS p ((res p z x).val:ℤ) ↔ NS p x from ⟨NS.of_mod e.symm,NS.of_mod e⟩,
    ← aux]
  exact ⟨NS.of_mod (e.mul (f.pow 2)),NS.of_mod (e.mul (f.pow 2)).symm⟩

def built (g m a b c : ℤ) : G := ⟨a,c,g*m,0,g,b⟩

structure Params (g h m a b c : ℤ) : Prop where
  pos : 0 < a*m-g
  det : (a*m-g)*c = h+m*b^2
  res : a*m-g ≡ 22*g [ZMOD h]

theorem Params.positive (w : Params g h m a b c) (pg : 0 < g)
    (ph : 0 < h) (pm : 0 < m) : (built g m a b c).Pos := by
  intro s ne
  let r := a*m-g
  have pr : 0 < r := w.pos
  have e : m*r*(built g m a b c).q s =
      g*r*(s.a+m*s.c)^2 + (r*s.a+m*b*s.b)^2 + m*h*s.b^2 := by
    simp only [r,G.q,built]
    linear_combination m*s.b^2*w.det
  suffices 0 < m*r*(built g m a b c).q s from
    pos_of_mul_pos_right this (mul_pos pm pr).le
  rw [e]
  by_cases hb : s.b = 0
  · rw [hb]
    by_cases ha : s.a = 0
    · have hc : s.c ≠ 0 := fun t => ne (by cases s;simp_all [o])
      rw [ha,zero_add];positivity
    · simp only [mul_zero,add_zero,ne_eq] at *
      positivity
  · positivity

theorem Params.mark (w : Params g h m a b c)
    (loc : ∀ p : ℤ, (p=3 ∨ p=5 ∨ p=7) → p ∣ g → NS p (-h*m))
    (hp : p=3 ∨ p=5 ∨ p=7) (dvd : p ∣ g*h) : (built g m a b c).Mark p := by
  by_cases dg : p ∣ g
  · refine ⟨e₁,e₂,?_⟩
    simp only [built,e₁,e₂,G.b,G.q,mul_one,mul_zero,one_pow,add_zero,zero_add,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
    apply ((NS.square_iff (x := b^2-a*c) (y := m) hp).mp _).1
    apply NS.of_mod _ (loc p hp dg)
    rw [Int.modEq_iff_dvd]
    obtain ⟨k,hk⟩ := dg
    refine ⟨-k*c*m,?_⟩
    have hh := w.det
    linear_combination -m*hh - c*m*hk
  have pr : Prime p := by rcases hp with rfl|rfl|rfl <;> norm_num <;> decide
  have dh := (pr.dvd_mul.mp dvd).resolve_left dg
  have ms : NS p (-22*g^2) := (NS.square_iff hp).mpr
    ⟨by rcases hp with rfl|rfl|rfl <;> decide,dg⟩
  refine ⟨e₁,e₃,?_⟩
  simp only [built,e₁,e₃,G.b,G.q,mul_one,mul_zero,one_pow,add_zero,zero_add,
    zero_pow (by decide : (2:ℕ) ≠ 0)]
  apply NS.of_mod _ ms
  convert ((w.res.of_dvd dh).symm.mul_left (-g)) using 1 <;> ring

theorem Params.represent (w : Params g h m a b c)
    (sm : Small (g*h)) (pg : 0 < g) (ph : 0 < h) (pm : 0 < m)
    (loc : ∀ p : ℤ, (p=3 ∨ p=5 ∨ p=7) → p ∣ g → NS p (-h*m)) :
    ∃ s, (base (g*h)).q s = g*m := by
  refine to_base sm ⟨built g m a b c,w.positive pg ph pm,?_,⟨e₃,?_⟩,fun _ => w.mark loc⟩
  · simp only [built,G.det]
    linear_combination g*w.det
  · simp [built,G.q,e₃]

end Pollock.Gram
