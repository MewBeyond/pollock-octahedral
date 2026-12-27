module

public import Pollock.Gram.Places

/-! Transport of the local conditions through square removal. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
variable {d n p q m : ℤ}

theorem Ram.prime (r : Ram d p) : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by unfold Ram at r;tauto

theorem Ram.pos (r : Ram d p) : 0 < p := by have := r.prime;omega

theorem Need.congr (r : Ram d p) (h : Need d p n)
    (e : n ≡ m [ZMOD precision p]) : Need d p m := by
  have f : n%precision p = m%precision p := e
  rcases r.prime with rfl|rfl|rfl|rfl
  · simp only [Need,ite_true] at h ⊢
    rwa [← show d*n%8 = d*m%8 from e.mul_left d]
  all_goals
    norm_num [Need,precision] at h f ⊢
    intro x y
    specialize h (by omega) (by omega)
    apply NS.of_mod _ h
    apply Int.ModEq.neg
    apply Int.ModEq.mul_left
    unfold Int.ModEq;omega

theorem at_place (hd : Small d) (r : Ram d p) :
    Aniso (base d) p ∧ (∀ n, Approx (base d) p n → Need d p n) := by
  have cd : d ∈ ([1,3,5,15,21] : List ℤ) := by simpa [Small] using hd
  have cp : p ∈ ([2,3,5,7] : List ℤ) := by simpa using r.prime
  have check := check_places d cd p cp r
  have pos : 0 < grid p := by unfold grid;split;decide;exact r.pos
  have dv : p^2 ∣ precision p := by unfold precision;split;subst p;decide;exact dvd_refl _
  have dp : p ∣ grid p := by unfold grid;split;subst p;decide;exact dvd_refl _
  have size : grid p * p = precision p := by simp only [grid,precision];split;subst p;decide;ring
  have tests (s : V) :
      (p^2 ∣ (base d).q s → p ∣ s.a ∧ p ∣ s.b ∧ p ∣ s.c) ∧ Need d p ((base d).q s) := by
    let a := res _ pos s.a
    let b := res _ pos s.b
    let c := res _ pos s.c
    have e : Same (grid p) s ⟨a.val,b.val,c.val⟩ :=
      ⟨res_eq pos _,res_eq pos _,res_eq pos _⟩
    obtain ⟨fixed,x,y⟩ := check a b c
    by_cases h : p=2 ∨ p ∣ (base d).q s
    swap
    · obtain ⟨ne,nd⟩ := not_or.mp h
      refine ⟨fun v => (nd ((dvd_pow_self p (by decide : 2 ≠ 0)).trans v)).elim,?_⟩
      rw [Need,ite_eq_right ne]
      exact fun t => (nd t).elim
    have test := fixed (h.imp_right (fun v => (dvd_sub_left v).mp
      (((e.q (base d)).of_dvd dp).dvd)))
    have E := test.congr e
    rw [size] at E
    refine ⟨?_,y.congr r E.symm⟩
    obtain ⟨i,j,k⟩ := (e.of_dvd dp).dvd
    rw [i,j,k]
    exact fun v => x (by
      have := (E.of_dvd dv).dvd
      exact (dvd_sub_left v).mp this)
  refine ⟨fun s => (tests s).1,?_⟩
  intro n ap
  have ex : ∃ k : ℕ, precision p = p^k := by
    unfold precision
    split
    · subst p;exact ⟨3,by decide⟩
    · exact ⟨2,rfl⟩
  obtain ⟨k,hk⟩ := ex
  obtain ⟨s,hs⟩ := ap k
  exact (tests s).2.congr r (by rw [hk];exact hs)

def Conditions (d n : ℤ) : Prop := ∀ p, Ram d p → Approx (base d) p n

theorem Conditions.div (hd : Small d) (cq : q=2 ∨ q=3 ∨ q=5 ∨ q=7)
    (H : Conditions d (q^2*n)) : Conditions d n := by
  intro p r
  by_cases e : p = q
  · subst q
    exact (H p r).divide r.pos (at_place hd r).1
  have co : IsCoprime q p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    rcases r.prime with rfl|rfl|rfl|rfl <;> rcases cq with rfl|rfl|rfl|rfl <;>
      first | exact (e rfl).elim | decide
  exact (H p r).cancel co

end Pollock.Gram
