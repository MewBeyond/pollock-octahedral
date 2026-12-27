module

public import Pollock.Companion.Prefix

/-! A second local evaluation, using all three factors of the split cubic.
    At common depth k the symmetric parameter retains one extra digit. -/
@[expose] public section
namespace Pollock.Companion

section Factor
variable {A : Type*} [CommRing A] {x y z H σ : A}

def productAt (U C i q t x y z σ : A) :=
  t*(x+q*i*t-y)*(x+q*i*t-z)-U*σ-2*C*(q*i)^2

theorem product_identity (U C i q t : A) (hs : x+y+z = 3*H)
    (he : σ = 2*(x*y+y*z+z*x)-6*H^2) :
    atRoot U C i q t x H σ = 2*productAt U C i q t x y z σ := by
  unfold atRoot productAt
  linear_combination t*he + (4*t*x+2*q*i*t^2)*hs

theorem j_value {v i j q t : A} (hv : v*i = 1) (hj : j = v*x+q*t) :
    j*i = x+q*i*t := by
  linear_combination i*hj+x*hv

end Factor

variable {k : ℕ} {x y z x' y' z' H H' σ σ' : ℤ_[3]}

theorem Agree.triple {m : ℕ} {a b : ℤ_[3]} (h : Agree m a b) :
    Agree (m+1) (3*a) (3*b) := by
  unfold Agree at *
  rw [pow_succ',← mul_sub]
  exact mul_dvd_mul dvd_rfl h

theorem sigma_extra (hx : Agree (k+1) x x') (hy : Agree (k+1) y y')
    (hz : Agree (k+1) z z') (h : x+y+z = 3*H) (h' : x'+y'+z' = 3*H')
    (u : σ = 2*(x*y+y*z+z*x)-6*H^2)
    (u' : σ' = 2*(x'*y'+y'*z'+z'*x')-6*H'^2) :
    Agree (k+1) σ σ' := by
  have d := ((shared_prefix hx hy hz h h' u u').1.pow 2).triple
  have a := ((hx.mul hy).add (hy.mul hz)).add (hz.mul hx)
  rw [u,u',show (6:ℤ_[3]) = 2*3 by norm_num,mul_assoc 2 3,mul_assoc 2 3]
  exact ((Agree.refl _ _).mul a).sub ((Agree.refl _ _).mul d)

theorem product_prefix {t t' m m' : ℤ_[3]} (U C i q : ℤ_[3])
    (hx : Agree (k+1) x x') (hy : Agree (k+1) y y') (hz : Agree (k+1) z z')
    (ht : Agree (k+1) t t') (hs : Agree (k+1) σ σ')
    (a : productAt U C i q t x y z σ = 6*m)
    (b : productAt U C i q t' x' y' z' σ' = 6*m') :
    Agree k m m' := by
  have h := hx.add ((Agree.refl _ (q*i)).mul ht)
  have d := (((ht.mul (h.sub hy)).mul (h.sub hz)).sub
    ((Agree.refl _ U).mul hs)).sub (Agree.refl _ (2*C*(q*i)^2))
  unfold productAt at a b
  rw [a,b,show (6:ℤ_[3]) = 3*2 by norm_num,mul_assoc 3 2,mul_assoc 3 2] at d
  have r := d.drop
  unfold Agree at r ⊢
  rw [← mul_sub] at r
  have un : IsUnit (2:ℤ_[3]) := by
    apply Lattice.unit_of_residue
    rw [map_ofNat]
    decide
  exact un.dvd_mul_left.mp r

theorem product_digit {f : Triple} {v w q j s X e d r : ℕ}
    (hq : q = 3^d) (u : ℤ_[3]) (hu : (↑(R*s:ℕ):ℤ_[3])*u = 1)
    (hv : v*w = R) (t : ℤ_[3])
    (hr : phi (-8*e*u^2) (X*u) (u^2) x = 0)
    (hj : (j:ℤ_[3]) = v*x+q*t)
    (hs : x+y+z = 3*(X*u))
    (he : u^2 = 2*(x*y+y*z+z*x)-6*(X*u)^2)
    (h : (3:ℤ_[3])^(k+1) ∣
      productAt (A:=ℤ_[3]) f.U f.C (↑(w*s:ℕ)*u) q t x y z (u^2)-6*r) :
    left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*r) [MOD 3*q*3^k] := by
  apply root_digit hq u hu hv x t hr hj
  rw [product_identity _ _ _ _ _ hs he,show (12:ℤ_[3]) = 2*6 by norm_num,
    mul_assoc 2 6,← mul_sub]
  exact dvd_mul_of_dvd_right h _

end Pollock.Companion
