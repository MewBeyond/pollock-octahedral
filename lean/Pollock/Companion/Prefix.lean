module

public import Pollock.Companion.Dyadic

/-! Precision accounting at three. Agreement is equality of low ternary
    digits. Each quotient by three consumes precisely one digit. -/
@[expose] public section
namespace Pollock.Companion

def Agree (k : ℕ) (a b : ℤ_[3]) := (3:ℤ_[3])^k ∣ a-b

namespace Agree
variable {k b : ℕ} {a a' c c' : ℤ_[3]}

theorem refl (k : ℕ) (a : ℤ_[3]) : Agree k a a := by simp [Agree]

theorem lower (h : Agree k a c) (hb : b ≤ k) : Agree b a c :=
  dvd_trans (pow_dvd_pow _ hb) h

theorem add (h : Agree k a a') (g : Agree k c c') :
    Agree k (a+c) (a'+c') := by
  unfold Agree
  rw [show a+c-(a'+c') = (a-a')+(c-c') by ring]
  exact dvd_add h g

theorem sub (h : Agree k a a') (g : Agree k c c') :
    Agree k (a-c) (a'-c') := by
  unfold Agree
  rw [show a-c-(a'-c') = (a-a')-(c-c') by ring]
  exact dvd_sub h g

theorem mul (h : Agree k a a') (g : Agree k c c') :
    Agree k (a*c) (a'*c') := by
  unfold Agree
  rw [show a*c-a'*c' = (a-a')*c + a'*(c-c') by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

theorem pow (n : ℕ) (h : Agree k a a') : Agree k (a^n) (a'^n) := by
  induction n with
  | zero => simpa using refl k 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem divide (h : Agree (b+k) ((3:ℤ_[3])^b*a) ((3:ℤ_[3])^b*a')) :
    Agree k a a' := by
  unfold Agree at *
  rw [pow_add,← mul_sub] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (3:ℤ_[3]) ≠ 0))).mp h

theorem drop (h : Agree (k+1) (3*a) (3*a')) : Agree k a a' := by
  apply divide (b:=1)
  rwa [pow_one,add_comm]

end Agree

variable {k b : ℕ} {x y z x' y' z' H H' σ σ' : ℤ_[3]}

theorem shared_prefix (hx : Agree (k+1) x x') (hy : Agree (k+1) y y')
    (hz : Agree (k+1) z z') (h : x+y+z = 3*H) (h' : x'+y'+z' = 3*H')
    (u : σ = 2*(x*y+y*z+z*x)-6*H^2)
    (u' : σ' = 2*(x'*y'+y'*z'+z'*x')-6*H'^2) :
    Agree k H H' ∧ Agree k σ σ' := by
  have r := (hx.add hy).add hz
  rw [h,h'] at r
  have a := ((hx.mul hy).add (hy.mul hz)).add (hz.mul hx)
  rw [u,u']
  exact ⟨r.drop,((Agree.refl _ _).mul (a.lower (by omega))).sub
    ((Agree.refl _ _).mul (r.drop.pow 2))⟩

theorem local_prefix {v j w w' : ℤ_[3]}
    (h : v*x+3^b*w = j) (h' : v*x'+3^b*w' = j)
    (hx : Agree (b+(k+1)) x x') : Agree (k+1) w w' := by
  apply Agree.divide (b:=b)
  rw [show (3:ℤ_[3])^b*w = j-v*x by linear_combination h,
    show (3:ℤ_[3])^b*w' = j-v*x' by linear_combination h']
  exact (Agree.refl _ _).sub ((Agree.refl _ _).mul hx)

noncomputable def tritValue (i q w ρ H σ t d : ℤ_[3]) :=
  t*σ+2*w*(ρ-H)^2+2*(q*i)*w^2*(ρ-H)+2*(q*i)^2*d

theorem value_prefix {w w' t t' d d' : ℤ_[3]} (U C i q : ℤ_[3])
    (hw : Agree (k+1) w w') (hx : Agree k x x') (hH : Agree k H H') (hv : Agree k σ σ')
    (ht : w-2*U = 3*t) (ht' : w'-2*U = 3*t') (hd : w^3-2*C = 3*d)
    (hd' : w'^3-2*C = 3*d') :
    Agree k (tritValue i q w x H σ t d) (tritValue i q w' x' H' σ' t' d') := by
  have e := hw.sub (Agree.refl _ (2*U))
  rw [ht,ht'] at e
  have a := (hw.pow 3).sub (Agree.refl _ (2*C))
  rw [hd,hd'] at a
  have u := hw.lower (by omega : k ≤ k+1)
  have y := hx.sub hH
  exact (((e.drop.mul hv).add (((Agree.refl _ _).mul u).mul (y.pow 2))).add
    (((Agree.refl _ _).mul (u.pow 2)).mul y)).add ((Agree.refl _ _).mul a.drop)

theorem digit_transfer {w t d V : ℤ_[3]} (U C i q : ℤ_[3]) (r : ℕ)
    (ht : w-2*U = 3*t) (hd : w^3-2*C = 3*d)
    (he : Agree k (tritValue i q w x H σ t d) V)
    (hr : Agree k V (4*r)) :
    (3:ℤ_[3])^(k+1) ∣ atRoot U C i q w x H σ - 12*r := by
  have comb := dvd_add (show (3:ℤ_[3])^k ∣ _ from he) (show (3:ℤ_[3])^k ∣ _ from hr)
  rw [sub_add_sub_cancel] at comb
  rw [division _ _ _ _ _ _ _ _ _ _ ht hd,
    show (12:ℤ_[3])*r = 3*(4*r) by ring,← mul_sub,pow_succ']
  exact mul_dvd_mul dvd_rfl comb

end Pollock.Companion
