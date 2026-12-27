module

public import Pollock.Gram.Parameters

/-! Regularity of five base lattices, using only the ramified places. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
variable {d n : ℕ}

theorem regular_core (hd : Small d) (hn : 0 < n)
    (H : Conditions d n) : ∃ s, (base d).q s = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  by_cases red : Primitive n
  · obtain ⟨g,h,m,dd,nn,w⟩ := split_off hd hn red H
    rw [dd,nn,Nat.cast_mul,Nat.cast_mul]
    exact w.represent
  have dv : ∃ p : ℕ, (p=2 ∨ p=3 ∨ p=5 ∨ p=7) ∧ p^2 ∣ n := by
    unfold Primitive at red
    by_cases e : 4 ∣ n
    · exact ⟨2,by decide,e⟩
    by_cases f : 9 ∣ n
    · exact ⟨3,by decide,f⟩
    by_cases t : 25 ∣ n
    · exact ⟨5,by decide,t⟩
    exact ⟨7,by decide,by tauto⟩
  obtain ⟨p,hp,q,rfl⟩ := dv
  have pq := Nat.pos_of_mul_pos_left hn
  have lt : q < p^2*q := by
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num <;> omega
  rw [Nat.cast_mul,Nat.cast_pow] at H
  obtain ⟨s,eq⟩ := ih q lt pq (Conditions.div hd (by omega) H)
  exact ⟨s.smul p,by rw [G.smul,eq,Nat.cast_mul,Nat.cast_pow]⟩

theorem base_regular (d : ℕ) (hd : Small d) (lt : d < 21) : Regular (base d) := by
  intro n pn loc
  have h : Conditions d n := by
    intro p r
    apply loc
    simp
    rcases r.prime with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    unfold Ram at r
    unfold Small at hd
    omega
  have e : (n.toNat:ℤ) = n := by omega
  rw [← e] at h ⊢
  exact regular_core hd (by omega) h

end Pollock.Gram
