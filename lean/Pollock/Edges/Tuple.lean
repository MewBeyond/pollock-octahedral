module

public import Pollock.Edges.Local

/-! A tuple of four possible marked primes. The trace divisibility
    follows from the local exchange test alone. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz

def p3 : Place := ⟨3,by decide,by decide⟩
def p5 : Place := ⟨5,by decide,by decide⟩
def p13 : Place := ⟨13,by decide,by decide⟩
def p19 : Place := ⟨19,by decide,by decide⟩

abbrev Tuples (A : ℕ) := (Fin (flag A 3) → L p3) × (Fin (flag A 5) → L p5) ×
    (Fin (flag A 13) → L p13) × (Fin (flag A 19) → L p19)

def allLines {A : ℕ} (t : Tuples A) (F : ∀ v : Place, L v → Prop) :=
  (∀ i, F p3 (t.1 i)) ∧ (∀ i, F p5 (t.2.1 i)) ∧
  (∀ i, F p13 (t.2.2.1 i)) ∧ (∀ i, F p19 (t.2.2.2 i))

theorem prime_cases {A : ℕ} (ha : A ∣ 3705) {v : Place} (h : v.p ∣ A) :
    v = p3 ∨ v = p5 ∨ v = p13 ∨ v = p19 := by
  have e : v.p ∣ 3*5*13*19 := h.trans ha
  have u := v.prime
  rw [u.dvd_mul,u.dvd_mul,u.dvd_mul,
    Nat.prime_dvd_prime_iff_eq u (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq u (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq u (by decide : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq u (by decide : Nat.Prime 19)] at e
  obtain ⟨p,hp,ho⟩ := v
  dsimp only at e
  rcases e with ((e|e)|e)|e <;> subst p <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))

theorem active {A : ℕ} (ha : A ∣ 3705) {t : Tuples A} {F : ∀ v : Place, L v → Prop}
    (h : allLines t F) (v : Place) (hd : v.p ∣ A) : ∃ l, F v l := by
  rcases prime_cases ha hd with rfl|rfl|rfl|rfl
  · exact ⟨_,h.1 ⟨0,by change 3 ∣ A at hd;simp [flag,hd]⟩⟩
  · exact ⟨_,h.2.1 ⟨0,by change 5 ∣ A at hd;simp [flag,hd]⟩⟩
  · exact ⟨_,h.2.2.1 ⟨0,by change 13 ∣ A at hd;simp [flag,hd]⟩⟩
  · exact ⟨_,h.2.2.2 ⟨0,by change 19 ∣ A at hd;simp [flag,hd]⟩⟩

variable {A : ℕ} (D : Base) (q : Element) (t : Tuples A)

def test := (∀ v : Place, ¬v.p ∣ A → IsUnit (mat D q v).det) ∧ allLines t (fixes D q)

def directions := allLines t (fun v => stable (bar D q v))

def admissible (A : ℕ) (q : Element) := size q ∣ 2*A ∧ size q ∣ (tr q).natAbs

theorem restrict_odd (ha : A ∣ 3705) (h : test D q t) (v : Place) (hd : v.p ∣ size q) :
    v.p ∣ A ∧ ¬v.p*v.p ∣ size q ∧ v.p ∣ (tr q).natAbs := by
  have hb : v.p ∣ A := by
    by_contra e
    exact (unit D q v).mp (h.1 v e) hd
  obtain ⟨l,hl⟩ := active ha h.2 v hb
  exact ⟨hb,trigger _ _ _ l hl hd⟩

theorem restrict (ha : A ∣ 3705) (hp : primitive q) (h : test D q t) :
    admissible A q := by
  have hs : Squarefree (size q) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr e
    rcases pr.eq_two_or_odd with rfl|odd
    · exact hp.2 2 pr (two_content e)
    · exact (restrict_odd D q t ha h ⟨p,pr,odd⟩ (dvd_of_mul_right_dvd e)).2.1 e
  constructor
  · apply prime_test hs
    intro p pr e
    rcases pr.eq_two_or_odd with rfl|odd
    · exact dvd_mul_right ..
    · exact dvd_mul_of_dvd_right (restrict_odd D q t ha h ⟨p,pr,odd⟩ e).1 _
  apply prime_test hs
  intro p pr e
  rcases pr.eq_two_or_odd with rfl|odd
  · exact two_trace _ e
  exact (restrict_odd D q t ha h ⟨p,pr,odd⟩ e).2.2

theorem criteria (ha : A ∣ 3705) (hp : primitive q) :
    test D q t ↔ admissible A q ∧ directions D q t := by
  have eq (h : admissible A q) :
      allLines t (fixes D q) ↔ directions D q t := by
    simp only [directions,allLines,reduce_edge D q _ _ (sf ha h.1) h.2]
  constructor
  · intro h
    have e := restrict _ _ _ ha hp h
    exact ⟨e,(eq e).mp h.2⟩
  rintro ⟨h,e⟩
  refine ⟨?_,(eq h).mpr e⟩
  intro v hd
  rw [unit]
  intro w
  have p := (v.prime.dvd_mul.mp (w.trans h.1)).resolve_right hd
  have h₂ := (Nat.prime_dvd_prime_iff_eq v.prime Nat.prime_two).mp p
  have := v.odd
  omega

end Pollock.Edges
