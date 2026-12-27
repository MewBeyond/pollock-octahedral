module

public import Pollock.Cusp.Lift

/-! The unit action on primitive pairs is free, including when the
    first entry has a common factor with the modulus. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Row

variable {N d : ℕ} [NeZero N]

def scale (u : (ZMod N)ˣ) (r : Bottom N d) : Bottom N d :=
  (⟨u.val.val*r.1.val%N,Nat.mod_lt _ (NeZero.pos N),by
    rw [Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm,
      (ZMod.val_coe_unit_coprime u).gcd_mul_left_cancel,Nat.gcd_comm,r.1.property.2]⟩,
   ⟨u.val.val*r.2.val%N,Nat.mod_lt _ (NeZero.pos N),by
    have h : (u.val.val*r.2.val)%N ≡ u.val.val*r.2.val [MOD d] :=
      Nat.ModEq.of_dvd (divides r) (by simp [Nat.ModEq])
    have hu : u.val.val.Coprime N := ZMod.val_coe_unit_coprime u
    have co := (hu.coprime_dvd_right (divides r)).mul_left r.2.property.2.symm
    exact Nat.Coprime.symm (h.gcd_eq.trans co)⟩)

@[simp] theorem scale_left (u : (ZMod N)ˣ) (r : Bottom N d) :
    left (scale u r) = u.val*left r := by simp [left,scale]

@[simp] theorem scale_right (u : (ZMod N)ˣ) (r : Bottom N d) :
    right (scale u r) = u.val*right r := by simp [right,scale]

@[simp] theorem scale_one (r : Bottom N d) : scale 1 r = r := by apply ext <;> simp

theorem scale_mul (u v : (ZMod N)ˣ) (r : Bottom N d) :
    scale (u*v) r = scale u (scale v r) := by apply ext <;> simp [mul_assoc]

theorem free {r : Bottom N d} {u v : (ZMod N)ˣ} (h : scale u r = scale v r) : u = v := by
  obtain ⟨a,b,e⟩ := unimodular r
  have hx := congrArg left h
  have hy := congrArg right h
  simp only [scale_left,scale_right] at hx hy
  apply Units.ext
  linear_combination a*hy-b*hx-(u.val-v.val)*e

def relation (N d : ℕ) [NeZero N] : Setoid (Bottom N d) where
  r r s := ∃ u : (ZMod N)ˣ, scale u r = s
  iseqv := by
    constructor
    · exact fun r => ⟨1,scale_one r⟩
    · rintro r _ ⟨u,rfl⟩
      exact ⟨u⁻¹,by rw [← scale_mul,inv_mul_cancel,scale_one]⟩
    · rintro r _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨v*u,scale_mul _ _ _⟩

abbrev Coset (N d : ℕ) [NeZero N] := Quotient (relation N d)

def project (r : Bottom N d) : Coset N d := Quotient.mk _ r

theorem project_scale (u : (ZMod N)ˣ) (r : Bottom N d) :
    project (scale u r) = project r := by
  symm
  apply Quotient.sound
  exact ⟨u,rfl⟩

theorem project_out (i : Coset N d) : project i.out = i := Quotient.out_eq i

theorem finite (N d : ℕ) [NeZero N] : Finite (Coset N d) := by
  have : Finite (Bottom N d) := Finite.of_injective (fun r : Bottom N d => (left r,right r))
    (by intro r s h; exact ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  exact Finite.of_surjective project fun i => ⟨i.out,project_out i⟩

noncomputable instance cosetFintype (N d : ℕ) [NeZero N] : Fintype (Coset N d) :=
  @Fintype.ofFinite _ (finite N d)

def partition (N d : ℕ) [NeZero N] : (Coset N d × (ZMod N)ˣ) ≃ Bottom N d :=
  Equiv.ofBijective (fun p => scale p.2 p.1.out) (by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change scale u i.out = scale v j.out at h
      have e := congrArg project h
      rw [project_scale,project_scale,project_out,project_out] at e
      subst j
      rw [free h]
    · intro r
      obtain ⟨u,hu⟩ := Quotient.exact (project_out (project r))
      exact ⟨(project r,u),hu⟩)

theorem card (j : Fin 64) : Fintype.card (Coset 29640 (divisor j)) = count j := by
  rw [← Nat.card_eq_fintype_card]
  exact coset_card j (partition _ _)

end Pollock.Waibel.Row
