module

public import Pollock.Arithmetic

/-! An integral Hamilton model for the diagonal lattice. Its inverse map is
    expressed by three dot products, so integrality can be checked locally. -/
@[expose] public section
namespace Pollock.Lattice

structure V (R : Type*) where
  x : R
  y : R
  z : R

variable {R : Type*} [CommRing R]

def sqn (v : V R) := v.x^2 + v.y^2 + v.z^2

def di (v : V R) := 17*v.x + 13*v.y + 6*v.z
def dj (v : V R) := -5*v.x + 13*v.y - 14*v.z
def dk (v : V R) := -10*v.x + 8*v.y + 11*v.z

def axes (x y z : R) : V R :=
  ⟨17*x-5*y-10*z, 13*x+13*y+8*z, 6*x-14*y+11*z⟩

def incl (x y z : R) := axes (15*x) (19*y) (26*z)

def good (v : V R) := 7410 ∣ di v ∧ 7410 ∣ dj v ∧ 7410 ∣ dk v

def scale (r : R) (v : V R) : V R := ⟨r*v.x,r*v.y,r*v.z⟩

omit [CommRing R] in
theorem extV {u v : V R} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u
  cases v
  congr

theorem axes_norm (x y z : R) : sqn (axes x y z) = 494*x^2+390*y^2+285*z^2 := by
  unfold sqn axes
  dsimp
  ring

theorem incl_norm (x y z : R) :
    sqn (incl x y z) = 7410*(15*x^2+19*y^2+26*z^2) := by
  rw [incl,axes_norm]
  ring

theorem dual (v : V R) : incl (di v) (dj v) (dk v) = scale 7410 v := by
  apply extV <;> simp only [incl,axes,di,dj,dk,scale] <;> ring

theorem inverse (x y z : R) :
    di (incl x y z) = 7410*x ∧ dj (incl x y z) = 7410*y ∧ dk (incl x y z) = 7410*z := by
  simp only [incl,axes,di,dj,dk]
  constructor
  · ring
  constructor <;> ring

theorem dual_norm (v : V R) :
    15*(di v)^2 + 19*(dj v)^2 + 26*(dk v)^2 = 7410*sqn v := by
  unfold di dj dk sqn
  ring

theorem good_iff [IsDomain R] (h : (7410:R) ≠ 0) (v : V R) :
    good v ↔ ∃ x y z, v = incl x y z := by
  constructor
  · rintro ⟨⟨x,ex⟩,⟨y,ey⟩,⟨z,ez⟩⟩
    refine ⟨x,y,z,?_⟩
    have he := dual v
    rw [ex,ey,ez] at he
    have eq : scale 7410 (incl x y z) = scale 7410 v := by
      rw [← he]
      apply extV <;> simp only [incl,axes,scale] <;> ring
    symm
    exact extV (mul_left_cancel₀ h (congrArg V.x eq))
      (mul_left_cancel₀ h (congrArg V.y eq)) (mul_left_cancel₀ h (congrArg V.z eq))
  · rintro ⟨x,y,z,rfl⟩
    obtain ⟨a,b,c⟩ := inverse x y z
    exact ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩⟩

theorem scale_good (r : R) {v : V R} (h : good v) : good (scale r v) := by
  obtain ⟨⟨x,ex⟩,⟨y,ey⟩,⟨z,ez⟩⟩ := h
  refine ⟨⟨r*x,?_⟩,⟨r*y,?_⟩,⟨r*z,?_⟩⟩
  · unfold di at *
    dsimp only [scale]
    linear_combination r*ex
  · unfold dj at *
    dsimp only [scale]
    linear_combination r*ey
  · unfold dk at *
    dsimp only [scale]
    linear_combination r*ez

/-- The external toric construction need only land in these residue lines.
    The factor g has not been applied yet. -/
def OrbitWitness {m : ℕ} (q : Shape m) : Prop := ∃ v : V ℤ,
  sqn v = 2*q.A*q.t*(q.s:ℤ)^2 ∧
  (2*q.A:ℤ) ∣ di v ∧ (2*q.A:ℤ) ∣ dj v ∧ (2*q.A:ℤ) ∣ dk v

theorem witness_form {m : ℕ} {q : Shape m} (h : OrbitWitness q) : ByForm m := by
  obtain ⟨v,hn,⟨x,ex⟩,⟨y,ey⟩,⟨z,ez⟩⟩ := h
  have h₁ : (q.g : ℤ)*q.A = 3705 := by exact_mod_cast q.level
  have h₂ : (q.g : ℤ)*q.t*(q.s:ℤ)^2 = m := by exact_mod_cast q.split
  have hd := dual_norm v
  rw [hn,ex,ey,ez] at hd
  have hA : 0 < (q.A:ℤ) := by exact_mod_cast q.ap
  have e : (m:ℤ) = 15*x^2+19*y^2+26*z^2 := by
    apply mul_left_cancel₀ (by positivity : (2*(q.A:ℤ))^2 ≠ 0)
    rw [← h₂]
    linear_combination -hd + 4*q.A*q.t*(q.s:ℤ)^2*h₁
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  unfold ternary
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [sq_abs] using e

end Pollock.Lattice
