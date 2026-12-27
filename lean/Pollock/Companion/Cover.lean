module

public import Pollock.Companion.Forms

/-! The precise finite hypothesis of the companion computation.
    Geometric endpoints use a common integer grid. The last three inputs
    are residue classes modulo the maximum required period. -/
@[expose] public section
namespace Pollock.Companion

def R : ℕ := 2^32
def modulus : ℕ := 2^8*3^5*5
def period : ℕ := 12*3^17*modulus
def Triple.U (f : Triple) := f.a+f.b+f.c
def Triple.C (f : Triple) := f.a^3+f.b^3+f.c^3

/-- Both sides are natural numbers. Their difference equals
    12 q times the residual, for the corresponding actual inputs. -/
def left (j w s X : ℕ) :=
  j*(6*X^2+1)+2*j^3*(w*s)^2

def right (f : Triple) (v w q j s X e : ℕ) :=
  24*v*e+2*f.U*q+6*X*j^2*(w*s)+4*f.C*q^3*(w*s)^2

def Residue (f : Triple) (v w q j r s X e : ℕ) : Prop :=
  left j w s X ≡ right f v w q j s X e + 12*q*r [MOD 12*q*modulus]

structure Box (f : Triple) (y z v w q j : ℕ) : Prop where
  split : v*w = R
  third : q ∣ 3^17
  pos : 0 < f.a
  sorted : f.a ≤ f.b ∧ f.b ≤ f.c
  largest : f.c*(q*w) ≤ 4*R
  low : z+1 ≤ j*w
  high : j*w < y+z
  lower : (y+z+1-j*w)^3 + 2*f.C*(q*w)^3 + 2^46 ≤ y^3
  upper : (y+1)^3 ≤ (y+1+z-j*w)^3 + (2*f.C+6*f.a^3)*(q*w)^3

def Solved (pool : List Triple) (y z s X e : ℕ) : Prop :=
  ∃ (f : Triple) (v w q j r : ℕ), Box f y z v w q j ∧ r < modulus ∧
    Residue f v w q j r s X e ∧ Passes pool f r

def Cover (pool : List Triple) : Prop :=
  ∀ y z : ℕ, 2*R ≤ y → y < 4*R → z < 8*R →
    ∀ s X e : Fin period, s.val.Coprime 15 → Solved pool y z s.val X.val e.val

variable {f : Triple} {v w q j r s X e y z : ℕ}

theorem Residue.change {s' X' e' : ℕ} (h : Residue f v w q j r s X e)
    (hq : q ∣ 3^17) (hs : s ≡ s' [MOD period]) (hx : X ≡ X' [MOD period])
    (he : e ≡ e' [MOD period]) : Residue f v w q j r s' X' e' := by
  have d : 12*q*modulus ∣ period :=
    mul_dvd_mul (Nat.mul_dvd_mul_left _ hq) dvd_rfl
  have a := (hs.of_dvd d).mul_left w
  have b := hx.of_dvd d
  have c := he.of_dvd d
  have l : left j w s X ≡ left j w s' X' [MOD 12*q*modulus] :=
    ((((b.pow 2).mul_left 6).add_right 1).mul_left j).add ((a.pow 2).mul_left _)
  have t : right f v w q j s X e ≡ right f v w q j s' X' e' [MOD 12*q*modulus] :=
    ((((c.mul_left _).add_right _).add (((b.mul_left 6).mul_right _).mul a))).add
      ((a.pow 2).mul_left _)
  exact (l.symm.trans h).trans (t.add_right _)

variable {pool : List Triple}

theorem Cover.full (C : Cover pool) (hy : 2*R ≤ y) (hy' : y < 4*R) (hz : z < 8*R)
    (hs : s.Coprime 15) (X e : ℕ) : Solved pool y z s X e := by
  let res (a : ℕ) : Fin period := ⟨a%period,Nat.mod_lt _ (by decide)⟩
  have cong (a : ℕ) : (res a).val ≡ a [MOD period] := Nat.mod_modEq a _
  have cop : (res s).val.Coprime 15 :=
    ((cong s).of_dvd (by decide : 15 ∣ period)).gcd_eq.trans hs
  obtain ⟨f,v,w,q,j,r,t,h,a,b⟩ := C y z hy hy' hz (res s) (res X) (res e) cop
  exact ⟨f,v,w,q,j,r,t,h,a.change t.third (cong s) (cong X) (cong e),b⟩

theorem Check.change {g : Triple} {p m h n : ℕ} (t : Check g h r p m)
    (e : n ≡ r [MOD p^m]) : Check g h n p m := by
  intro u hu
  exact t u (hu.trans e)

theorem Passes.change {n : ℕ} (h : Passes pool f r) (e : n ≡ r [MOD modulus]) :
    Passes pool f n := by
  obtain ⟨g,a,k,b,c,t,u,v⟩ := h
  exact ⟨g,a,k,b,c,t.change (e.of_dvd (by decide)),u.change (e.of_dvd (by decide)),
    v.change (e.of_dvd (by decide))⟩

end Pollock.Companion
