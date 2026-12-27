module

public import Pollock.Cusp.Gaussian

/-! Split the original theta series into congruence classes. Finite
    Fourier inversion gives the Gauss sums with the actual linear terms. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Real Complex ZMod

variable {c : ℕ} [NeZero c] {q : Integral}

def lift (x : Residues c) : Triple ℤ := fun i => (x i).val

def cell (x : Residues c) (v : Triple ℤ) := node c (lift x) v

theorem reduced (x : Residues c) (v : Triple ℤ) (i : Fin 3) :
    (cell x v i : ZMod c) = x i := by
  simp [cell,node,lift]

theorem eval_cell (q : Integral) (x : Residues c) (v : Triple ℤ) :
    ((q.eval (cell x v):ℤ) : ZMod c) = q.eval x := by
  simp [Integral.eval,reduced]

def blocks (c : ℕ) [NeZero c] : (Residues c × Triple ℤ) ≃ Triple ℤ :=
  Equiv.ofBijective (fun p => cell p.1 p.2) (by
    constructor
    · rintro ⟨x,v⟩ ⟨y,w⟩ h
      change cell x v = cell y w at h
      have e : x = y := by
        funext i
        rw [← reduced x v i,h,reduced]
      subst y
      have t : v = w := by
        funext i
        exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne c : (c:ℤ) ≠ 0)
          (add_left_cancel (congrFun h i) : (c:ℤ)*v i = c*w i)
      rw [t]
    · intro v
      let x : Residues c := fun i => v i
      have h (i : Fin 3) : (c:ℤ) ∣ v i-lift x i := by
        rw [← Int.modEq_iff_dvd,← ZMod.intCast_eq_intCast_iff]
        simp [lift,x]
      choose w hw using h
      refine ⟨(x,w),?_⟩
      funext i
      change lift x i + c*w i = v i
      rw [← hw]
      ring)

def linear (c : ℕ) (v : Triple ℤ) : Residues c →+ ZMod c where
  toFun x := (fun i => (v i:ZMod c)) ⬝ᵥ x
  map_zero' := dotProduct_zero _
  map_add' _ _ := dotProduct_add _ _ _

theorem linear_zero (c : ℕ) : linear c 0 = 0 := by
  ext x
  simp [linear,dotProduct]

theorem wave_residue (x : Residues c) (v : Triple ℤ) :
    residue c (lift x) v = stdAddChar (linear c v x) := by
  have h : linear c v x = ((v ⬝ᵥ lift x:ℤ) : ZMod c) := by
    simp [linear,dotProduct,lift]
  rw [h,stdAddChar_coe,residue,wave]
  push_cast
  congr 1
  ring

def matrixArg (z : ℂ) (b : ℤ) (c : ℕ) := z - 2*I*b/c

theorem cell_exp (q : Integral) (z : ℂ) (b : ℤ) (x : Residues c) (v : Triple ℤ) :
    direct q (matrixArg z b c) (cell x v) =
      stdAddChar ((b:ZMod c)*q.eval x) * direct q z (cell x v) := by
  rw [← eval_cell q x v,← Int.cast_mul,stdAddChar_coe,direct,direct,heat,heat,
    matrixArg,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem block (g : Genus q) {z : ℂ} (hz : 0 < z.re) (b : ℤ) (x : Residues c) :
    HasSum (fun v => stdAddChar ((b:ZMod c)*q.eval x + linear c v x) *
      (gain (z*c^2) * dual q (z*c^2)⁻¹ v))
      (∑' w, direct q (matrixArg z b c) (cell x w)) := by
  obtain ⟨-,hs,h⟩ := three g hz c (lift x)
  simp_rw [cell_exp,tsum_mul_left]
  unfold cell
  rw [h]
  apply ((hs.hasSum.mul_left (gain (z*c^2))).mul_left _).congr_fun
  intro v
  rw [AddChar.map_add_eq_mul,wave_residue]
  ring

theorem split (g : Genus q) {z : ℂ} (hz : 0 < z.re) (b : ℤ) (c : ℕ) [NeZero c] :
    HasSum (fun v => q.gauss b (linear c v) * (gain (z*c^2) * dual q (z*c^2)⁻¹ v))
      (∑' w, direct q (matrixArg z b c) w) := by
  have h : 0 < (matrixArg z b c).re := by
    rw [matrixArg,← Complex.ofReal_natCast,← Complex.ofReal_intCast]
    simp only [Complex.sub_re,div_ofReal_re,mul_re,ofReal_re,ofReal_im,
      mul_im,I_re,I_im,re_ofNat,im_ofNat]
    simpa using hz
  have hs := (blocks c).summable_iff.mpr (plain g h).1
  rw [← (blocks c).tsum_eq]
  change HasSum _ (∑' p, (direct q (matrixArg z b c) ∘ (blocks c)) p)
  rw [hs.tsum_prod,tsum_fintype]
  let term (x : Residues c) (v : Triple ℤ) :=
    stdAddChar ((b:ZMod c)*q.eval x + linear c v x) * (gain (z*c^2) * dual q (z*c^2)⁻¹ v)
  have w := hasSum_sum (s := Finset.univ) (f := term) (fun x _ => block g hz b x)
  apply w.congr_fun
  intro v
  rw [Integral.gauss,Finset.sum_mul]

end Pollock.Waibel.Jacobi
