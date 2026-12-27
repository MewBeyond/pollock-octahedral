module

public import Pollock.Companion.Partial

/-! Adaptive precision at two and three and a five-state test at five.
    The last two local values refer to the residual divided by (R s)^2. -/
@[expose] public section
namespace Pollock.Companion

structure Digits (f : Triple) (v w q j s X e l k a b c : ℕ) : Prop where
  precision : l ≤ 8 ∧ k ≤ 5
  two : left j w s X ≡ right f v w q j s X e + 12*q*a [MOD 4*2^l]
  three : left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*b) [MOD 3*q*3^k]
  five : left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*c) [MOD 5]

def Common (pool : List Triple) (f : Triple) (l k a b c : ℕ) : Prop :=
  ∃ g ∈ pool, ∃ h : ℕ, h ∣ 62208 ∧ Compatible f g h ∧
    Profile g h a 2 8 l ∧ Profile g h b 3 5 k ∧ Profile g h c 5 1 1

def SearchFor (pool : List Triple) : Prop :=
  ∀ y z : ℕ, 2*R ≤ y → y < 4*R → z < 8*R →
    ∀ s X e : Fin period, s.val.Coprime 15 →
    ∃ (f : Triple) (v w q j l k a b c : ℕ), Box f y z v w q j ∧
      a < 2^l ∧ b < 3^k ∧ c < 5 ∧ Digits f v w q j s.val X.val e.val l k a b c ∧
        Common pool f l k a b c

variable {f : Triple} {n v w q j s X e l k a b c r : ℕ}

theorem remove {y x m n d t : ℕ} (hd : d ∣ t)
    (he : x ≡ y+t*n [MOD d*m]) : y ≡ x [MOD d] := by
  apply Nat.ModEq.symm
  apply (he.of_mul_right m).trans
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd n)).add_left y

theorem Digits.exists_residue (D : Digits f v w q j s X e l k a b c)
    (hq : q ∣ 3^17) : ∃ r, r < modulus ∧ Residue f v w q j r s X e := by
  have p : 0 < q := Nat.pos_of_dvd_of_pos hq (by decide)
  have h2 := remove (by exact ⟨3*q,by ring⟩) D.two
  have h3 := remove (by exact ⟨4,by ring⟩) D.three
  have co : Nat.Coprime 4 (3*q) := (by decide : Nat.Coprime 4 3).mul_right
    (Nat.Coprime.of_dvd_right hq (by decide))
  have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h2,h3⟩
  rw [show 4*(3*q) = 12*q by ring] at h
  obtain ⟨t,ht⟩ := carry (by positivity) h modulus (by decide)
  exact ⟨t%modulus,Nat.mod_lt _ (by decide),ht.symm.trans
    (((Nat.mod_modEq t modulus).symm.mul_left' _).add_left _)⟩

theorem read_digit {d t m z : ℕ} (hd : 0 < d) (mul : d*t = 12*q)
    (cop : m.Coprime t) (hm : m ∣ modulus) (hr : Residue f v w q j r s X e)
    (hs : left j w s X ≡ right f v w q j s X e + 12*q*z [MOD d*m]) :
    r ≡ z [MOD m] := by
  have div : d*m ∣ 12*q*modulus := mul_dvd_mul
    (show d ∣ 12*q from ⟨t,mul.symm⟩) hm
  unfold Residue at hr
  have u := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ((hr.of_dvd div).symm.trans hs)
  rw [← mul,mul_assoc,mul_assoc] at u
  exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.mul_left_cancel' hd.ne' u)

variable {pool : List Triple}

theorem Digits.passes (D : Digits f v w q j s X e l k a b c)
    (hq : q ∣ 3^17) (hs : s.Coprime 15) (u : Common pool f l k a b c)
    (t : Residue f v w q j r s X e) : Passes pool f r := by
  have p : 0 < q := Nat.pos_of_dvd_of_pos hq (by decide)
  have h₂ : (2^l).Coprime (3*q) :=
    ((by decide : Nat.Coprime 2 3).mul_right (Nat.Coprime.of_dvd_right hq
      (by decide))).pow_left _
  have h₅ : Nat.Coprime 5 (12*q) := (by decide : Nat.Coprime 5 12).mul_right
    (Nat.Coprime.of_dvd_right hq (by decide))
  have hS : (R*s).Coprime 15 := (by decide : R.Coprime 15).mul_left hs
  obtain ⟨g,hg,h,hh,e',x,y,z⟩ := u
  refine ⟨g,hg,h,hh,e',x.direct D.precision.1 ?_,
    y.transport (by decide) D.precision.2 (hS.of_dvd_right (by decide)) ?_,
    z.transport (by decide) le_rfl (hS.of_dvd_right (by decide)) ?_⟩
  · exact read_digit (by decide) (by ring) h₂ ((Nat.pow_dvd_pow 2 D.precision.1).trans
      (by decide)) t D.two
  · exact read_digit (by positivity) (by ring) ((by decide : Nat.Coprime 3 4).pow_left _)
      ((Nat.pow_dvd_pow 3 D.precision.2).trans (by decide)) t D.three
  · exact read_digit (d:=1) (by decide) (by ring) h₅ (by decide) t
      (by simpa only [one_mul,pow_one] using D.five)

theorem SearchFor.cover (C : SearchFor pool) : Cover pool := by
  intro y z hy hy' hz s X e hs
  obtain ⟨f,v,w,q,j,l,k,a,b,c,B,_,_,_,D,t⟩ := C y z hy hy' hz s X e hs
  obtain ⟨r,h,hr⟩ := D.exists_residue B.third
  exact ⟨f,v,w,q,j,r,B,h,hr,D.passes B.third hs t hr⟩

end Pollock.Companion
