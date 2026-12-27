module

public import Pollock.Gram.Divide

/-! Peeling off the common part of the determinant and the target. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
def Part (g h : ℕ) : Prop := Small ((g:ℤ)*h)

instance (g h : ℕ) : Decidable (Part g h) := by unfold Part;infer_instance

structure Split (g h m : ℕ) : Prop where
  part : Part g h
  pos : 0 < m
  cop : Nat.Coprime m (g*h)
  four : ¬4 ∣ m
  two : (g*h=1 ∨ g*h=15 ∨ g*h=21) → h*m%8 ≠ 7
  odd : ∀ p : ℤ, (p=3 ∨ p=5 ∨ p=7) → p ∣ (g:ℤ) → NS p (-(h:ℤ)*m)

variable {g h m n d : ℕ}

theorem Part.list (u : Part g h) : g ∈ [1,3,5,7,15,21] ∧ h ∈ [1,3,5,7,15,21] := by
  have bound : g*h ≤ 21 := by
    exact_mod_cast Small.le u
  have pos : 0 < g*h := by
    unfold Part Small at u
    rw [← Nat.cast_mul] at u
    omega
  have aux : ∀ i j : Fin 22, Part i.val j.val →
      i.val ∈ [1,3,5,7,15,21] ∧ j.val ∈ [1,3,5,7,15,21] := by decide +kernel
  exact aux ⟨g,by have := Nat.le_of_dvd pos (dvd_mul_right g h);omega⟩
    ⟨h,by have := Nat.le_of_dvd pos (dvd_mul_left h g);omega⟩ u

theorem Part.facts (u : Part g h) :
    0 < g ∧ 0 < h ∧ Odd g ∧ Odd h ∧ Nat.Coprime g h ∧ Nat.Coprime (22*g) h ∧
    g^2 % 8 = 1 := by
  have test : ∀ a ∈ [1,3,5,7,15,21], ∀ b ∈ [1,3,5,7,15,21], Part a b →
      0 < a ∧ 0 < b ∧ Odd a ∧ Odd b ∧ Nat.Coprime a b ∧ Nat.Coprime (22*a) b ∧
      a^2 % 8 = 1 := by
    simp only [Nat.odd_iff]
    decide +kernel
  exact test g u.list.1 h u.list.2 u

theorem Part.prime_case (u : Part g h) (s : ¬(g*h=1 ∨ g*h=15 ∨ g*h=21)) :
    (g=1 ∧ h=3) ∨ (g=1 ∧ h=5) ∨ (g=3 ∧ h=1) ∨ (g=5 ∧ h=1) := by
  have test : ∀ a ∈ [1,3,5,7,15,21], ∀ b ∈ [1,3,5,7,15,21], Part a b → ¬(a*b=1 ∨ a*b=15 ∨ a*b=21) →
      (a=1 ∧ b=3) ∨ (a=1 ∧ b=5) ∨ (a=3 ∧ b=1) ∨ (a=5 ∧ b=1) := by decide +kernel
  exact test g u.list.1 h u.list.2 u s

def Primitive (n : ℕ) : Prop := ¬4 ∣ n ∧ ¬9 ∣ n ∧ ¬25 ∣ n ∧ ¬49 ∣ n

theorem Primitive.cop (u : Part g h) (hn : Primitive (g*m)) : Nat.Coprime m g := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp pg pm
  have pd : p ∣ 105 := pg.trans (by
    have v := u.list.1
    simp at v
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have pp := Nat.mul_dvd_mul pg pm
  rw [show 105 = 3*(5*7) by rfl,hp.dvd_mul,hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,Nat.prime_dvd_prime_iff_eq hp Nat.prime_five,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)] at pd
  rcases pd with rfl|rfl|rfl
  · exact hn.2.1 pp
  · exact hn.2.2.1 pp
  · exact hn.2.2.2 pp

theorem Part.odd_test (u : Part g h) (hn : Primitive (g*m))
    (H : Conditions ((g:ℤ)*h) ((g:ℤ)*m))
    (p : ℤ) (hp : p=3 ∨ p=5 ∨ p=7) (pd : p ∣ (g:ℤ)) : NS p (-(h:ℤ)*m) := by
  have r : Ram ((g:ℤ)*h) p := Or.inr ⟨hp,pd.mul_right _⟩
  have e := (at_place u r).2 _ (H p r)
  rw [Need,ite_eq_right (by omega)] at e
  have pr : ¬p^2 ∣ (g:ℤ)*m := by
    rw [← Nat.cast_mul]
    rcases hp with rfl|rfl|rfl
    · norm_num;exact_mod_cast hn.2.1
    · norm_num;exact_mod_cast hn.2.2.1
    · norm_num;exact_mod_cast hn.2.2.2
  specialize e (pd.mul_right _) pr
  obtain ⟨v,hv⟩ := pd
  have z : p ≠ 0 := by omega
  rw [hv,mul_assoc,mul_assoc p,Int.mul_ediv_cancel_left _ z,Int.mul_ediv_cancel_left _ z,
    show -(v*(h:ℤ)) * (v*m) = (-(h:ℤ)*m)*v^2 by ring] at e
  exact ((NS.square_iff hp).mp e).1

theorem Part.two_test (u : Part g h) (H : Conditions ((g:ℤ)*h) ((g:ℤ)*m))
    (t : g*h=1 ∨ g*h=15 ∨ g*h=21) : h*m%8 ≠ 7 := by
  have r : Ram ((g:ℤ)*h) 2 := Or.inl ⟨rfl,by rw [← Nat.cast_mul];omega⟩
  have e := (at_place u r).2 _ (H 2 r)
  simp only [Need,ite_true] at e
  rw [show (g:ℤ)*h*(g*m) = ((g^2 * (h*m) : ℕ):ℤ) by push_cast;ring] at e
  have v : g^2 * (h*m) % 8 ≠ 7 := by omega
  rw [Nat.mul_mod,u.facts.2.2.2.2.2.2,one_mul,Nat.mod_mod] at v
  exact v

theorem split_off (hd : Small d) (pn : 0 < n) (hn : Primitive n)
    (H : Conditions d n) : ∃ g h m : ℕ, d=g*h ∧ n=g*m ∧ Split g h m := by
  let g := n.gcd d
  let m := n/g
  let h := d/g
  have nd : n = g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have dd : d = g*h := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have cm : Nat.Coprime m h :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d pn)
  refine ⟨g,h,m,dd,nd,?_⟩
  rw [dd,Nat.cast_mul] at hd
  rw [nd] at hn pn
  rw [dd,nd,Nat.cast_mul,Nat.cast_mul] at H
  have u : Part g h := hd
  exact ⟨u,Nat.pos_of_mul_pos_left pn, (hn.cop u).mul_right cm,
    fun v => hn.1 (v.mul_left g),u.two_test H,u.odd_test hn H⟩

end Pollock.Gram
