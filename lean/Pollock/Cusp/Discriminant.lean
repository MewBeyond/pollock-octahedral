module

public import Pollock.Cusp.Genus
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The Gram matrix, its content at 2 and its determinant are determined
    by the prime-power isometries. Polarization works integrally. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Matrix
open scoped Matrix

abbrev Three (R : Type) := Matrix (Fin 3) (Fin 3) R

def Integral.gram (q : Integral) : Three ℤ :=
  !![2*q.a,q.ab,q.ca; q.ab,2*q.b,q.bc; q.ca,q.bc,2*q.c]

def Integral.reduceGram (q : Integral) (c : ℕ) : Three (ZMod c) :=
  (Int.castRingHom _).mapMatrix q.gram

variable {c : ℕ} {q : Integral}

def columns (e : Residues c ≃+ Residues c) : Three (ZMod c) :=
  Matrix.of (fun i j => e (Pi.single j 1) i)

theorem polar_entry (q : Integral) (e : Residues c ≃+ Residues c) (i j : Fin 3) :
    ((columns e)ᵀ*q.reduceGram c*columns e) i j =
      q.eval (e (Pi.single i 1 + Pi.single j 1)) -
      q.eval (e (Pi.single i 1)) - q.eval (e (Pi.single j 1)) := by
  simp [columns,Integral.eval,Integral.gram,Integral.reduceGram,Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

theorem columns_one (c : ℕ) : columns (AddEquiv.refl (Residues c)) = 1 := by
  ext i j
  simp [columns,Pi.single_apply,Matrix.one_apply]

theorem gram_change {s : Integral} (e : Residues c ≃+ Residues c)
    (h : ∀ x, q.eval (e x) = s.eval x) :
    (columns e)ᵀ*q.reduceGram c*columns e = s.reduceGram c := by
  ext i j
  have a := polar_entry s (AddEquiv.refl (Residues c)) i j
  rw [columns_one,transpose_one,one_mul,mul_one] at a
  rw [polar_entry,h,h,h]
  exact a.symm

theorem gram_back (q : Integral) (g : Genus q) (c : ℕ) [NeZero c] :
    ∃ e : Residues c ≃+ Residues c, ∀ x, mainForm.eval (e x) = q.eval x := by
  obtain ⟨e,h⟩ := g.equivalent c
  exact ⟨e.symm,fun x => by rw [← h,e.apply_symm_apply]⟩

theorem Genus.even (g : Genus q) (i j : Fin 3) : (2:ℤ) ∣ q.gram i j := by
  obtain ⟨e,h⟩ := gram_back q g 2
  have z : mainForm.reduceGram 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have w := gram_change e h
  rw [z,mul_zero,zero_mul] at w
  have t : (q.gram i j : ZMod 2) = 0 := congrArg (fun M : Three (ZMod 2) => M i j) w.symm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t

theorem det_change {s : Integral} (e : Residues c ≃+ Residues c)
    (h : ∀ x, q.eval (e x) = s.eval x) :
    (s.gram.det : ZMod c) = (columns e).det^2 * (q.gram.det : ZMod c) := by
  have w := congrArg Matrix.det (gram_change e h)
  rw [det_mul,det_mul,det_transpose,Integral.reduceGram,Integral.reduceGram,
    ← RingHom.map_det,← RingHom.map_det,Int.coe_castRingHom] at w
  rw [← w]
  ring

theorem main_det : mainForm.gram.det = 59280 := by
  norm_num [mainForm,Integral.gram,Matrix.det_fin_three]

theorem Genus.det_ne_zero (g : Genus q) : q.gram.det ≠ 0 := by
  intro h
  obtain ⟨e,k⟩ := g.equivalent 7
  have w := det_change e k
  rw [h,main_det,Int.cast_zero,mul_zero] at w
  exact (by decide : (59280 : ZMod 7) ≠ 0) w

theorem det_dvd {s : Integral} (e : Residues q.gram.det.natAbs ≃+ Residues q.gram.det.natAbs)
    (h : ∀ x, q.eval (e x) = s.eval x) : q.gram.det.natAbs ∣ s.gram.det.natAbs := by
  have w := det_change e h
  have z : (q.gram.det : ZMod q.gram.det.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [← Int.natAbs_dvd_natAbs]; simp)
  rw [z,mul_zero] at w
  have d := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp w)
  simpa using d

theorem Genus.discriminant (g : Genus q) : q.gram.det.natAbs = 59280 := by
  have : NeZero q.gram.det.natAbs := ⟨Int.natAbs_ne_zero.mpr g.det_ne_zero⟩
  have : NeZero mainForm.gram.det.natAbs := ⟨by rw [main_det]; decide⟩
  obtain ⟨e,h⟩ := g.equivalent q.gram.det.natAbs
  obtain ⟨f,k⟩ := gram_back q g mainForm.gram.det.natAbs
  have eq := Nat.dvd_antisymm (det_dvd e h) (det_dvd f k)
  rw [eq,main_det]
  rfl

end Pollock.Waibel
