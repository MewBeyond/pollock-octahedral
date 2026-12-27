module

public import Pollock.Hurwitz.Division

/-! Simultaneous vertex lifts by a right ideal modulo k².
    Congruences modulo k alone do not determine the generator norm.
    The two tests are the scalar k and a lift of the target matrix. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Quaternion Orbit.Split Pollock.Lattice
open scoped Quaternion

variable {R : Type*} [CommRing R]

def block (D : Data R) (z : ℍ[R]) : M R :=
  D.block z.re ⟨z.imI,z.imJ,z.imK⟩

theorem block_prod (D : Data R) (x y : ℍ[R]) :
    block D (x*y) = block D x * block D y := by
  unfold block
  rw [D.prod]
  congr 1
  · simp only [dot,re_mul]; ring
  · apply extV <;> simp only [imI_mul,imJ_mul,imK_mul] <;> ring

theorem block_sub (D : Data R) (x y : ℍ[R]) :
    block D (x-y) = block D x - block D y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,Data.block] <;> ring

def image (D : Data R) (x : H) := block D (eval D.t x)

theorem image_scalar (D : Data R) (a : ℕ) :
    image D (scalar a) = (a:R) • (1:M R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [image,block,eval,scalar,Data.block]

theorem image_det (D : Data R) (x : H) : (image D x).det = (size x:R) := by
  rw [image,block,D.determinant,eval_size D.half,normSq_def']
  simp only [nrd,sqn]
  ring

theorem image_prod (D : Data R) (x y : H) :
    image D (prod x y) = image D x * image D y := by
  simp only [image,eval_prod D.half,block_prod]

theorem image_sub (D : Data R) (x y : H) :
    image D (sub x y) = image D x - image D y := by
  simp only [image,eval_sub,block_sub]

theorem onto {l : ℕ} (D : Data (ZMod l)) :
    Function.Surjective (image D) := by
  intro B
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (D.scalar B)
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (D.vector B).x
  obtain ⟨c,hc⟩ := ZMod.intCast_surjective (D.vector B).y
  obtain ⟨d,hd⟩ := ZMod.intCast_surjective (D.vector B).z
  use grid a b c d
  rw [image,eval_grid D.half,ha,hb,hc,hd]
  exact D.recover B

/-- Choose the determinant equal to k by multiplying one column by a unit.
    For k=1 the target ring is the zero ring. -/
structure Vertex where
  k : ℕ
  pos : 0 < k
  odd : k%2 = 1
  D : Data (ZMod (k^2))
  A : M (ZMod (k^2))
  determinant : A.det = (k:ZMod (k^2))

namespace Vertex
variable (v : Vertex)

def ideal (x : H) : Prop := ∃ B, image v.D x = v.A * B

theorem closed : RightIdeal v.ideal where
  diff := by
    rintro x y ⟨B,h⟩ ⟨C,e⟩
    exact ⟨B-C,by rw [image_sub,h,e,mul_sub]⟩
  right := by
    rintro x ⟨B,h⟩ y
    exact ⟨B*image v.D y,by rw [image_prod,h,mul_assoc]⟩

theorem central : v.ideal (scalar v.k) :=
  ⟨v.A.adjugate,by rw [image_scalar,Matrix.mul_adjugate,v.determinant]⟩

theorem divisible {x : H} (hx : v.ideal x) : v.k ∣ size x := by
  obtain ⟨B,h⟩ := hx
  have : NeZero (v.k^2) := ⟨pow_ne_zero 2 v.pos.ne'⟩
  have e : (size x:ZMod (v.k^2)) = ((v.k*B.det.val:ℕ):ZMod (v.k^2)) := by
    rw [← image_det v.D,h,Matrix.det_mul,v.determinant,Nat.cast_mul,ZMod.natCast_zmod_val]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp e).dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))
    |>.mpr (dvd_mul_right ..)

theorem generator : ∃ g, v.ideal g ∧ size g = v.k ∧ ∀ x, v.ideal x → ∃ q, x = prod g q := by
  have h : rat (scalar v.k) ≠ 0 := by
    apply mt (size_zero _).mpr
    rw [size_scalar]
    exact pow_ne_zero _ v.pos.ne'
  obtain ⟨g,hg,_,div⟩ := principal v.closed ⟨_,v.central,h⟩
  refine ⟨g,hg,Nat.dvd_antisymm ?_ (v.divisible hg),div⟩
  obtain ⟨q,hq⟩ := div _ v.central
  have hk : size g ∣ v.k^2 := ⟨size q,by rw [← size_prod,← hq,size_scalar]⟩
  obtain ⟨w,hw⟩ := onto v.D v.A
  have hdet : (size w:ZMod (v.k^2)) = (v.k:ZMod (v.k^2)) := by
    rw [← image_det v.D,hw,v.determinant]
  obtain ⟨t,ht⟩ := div w ⟨1,by rw [hw,mul_one]⟩
  apply (((ZMod.natCast_eq_natCast_iff _ _ _).mp hdet).dvd_iff hk).mp
  exact ⟨size t,by rw [ht,size_prod]⟩

end Vertex
end Pollock.Hurwitz
