module

public import Pollock.Weights.Images

/-! An odd trace moves all three lines. Detect the displacement
    by its squared length before dividing out any powers of two. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

theorem separation {a : Z} {u : W} {f : rotations} (h : Plays a u f) (x : W) :
    nrd a u * sqn (diff (f.val x) x) = 4 * (sqn u * sqn x - dot u x ^ 2) := by
  have d (y : W) : sqn (diff y x) = sqn y + sqn x - 2*dot y x := by
    simp only [sqn,diff,dot]
    ring
  have e : nrd a u * dot (f.val x) x = dot (Lattice.turn a u x) x := by
    rw [← h x]
    simp only [dot,scale]
    ring
  rw [d,isometry,mul_sub,mul_left_comm (nrd a u),e]
  simp only [nrd,sqn,dot,Lattice.turn]
  ring

theorem pair_even (q : Element) (i : Fin 3) : (2:Z) ∣ dot (axis q) (lift i) := by
  fin_cases i
  · refine ⟨(q.b:Z) + q.c + q.d,?_⟩
    simp [dot,axis,vec,lift];ring
  · refine ⟨(q.c:Z) + q.d,?_⟩
    simp [dot,axis,vec,lift];ring
  · refine ⟨(q.b:Z) + q.d,?_⟩
    simp [dot,axis,vec,lift];ring

theorem fixed_even {q : Element} (h : rat q ≠ 0) (i : Fin 3)
    (e : act (proj q) i = i) : 2 ∣ (tr q).natAbs := by
  rw [perm_proj h] at e
  have c : modp ((spin q h).val (lift i)) = modp (lift i) := by
    rw [← model,reduce_lift]
    exact congrArg ray e
  have d := separation (spin_spec q h) (lift i)
  have l : sqn (lift i) = 2 := by fin_cases i <;> norm_num [sqn,lift]
  obtain ⟨m,hm⟩ := (reduce_eq _ _).mp c
  obtain ⟨k,hk⟩ := pair_even q i
  rw [hm,hk,l,norm_axis] at d
  have w : (2:Z) ∣ sqn (axis q) := by
    refine ⟨(size q:Z)*m+k^2,?_⟩
    apply mul_left_cancel₀ (by norm_num : (8:Z) ≠ 0)
    linear_combination -d
  have u : (2:Z) ∣ (tr q:Z)^2 := by
    rw [← add_sub_cancel_right ((tr q:Z)^2) (sqn (axis q)),← nrd,norm_axis]
    exact dvd_sub (dvd_mul_of_dvd_left (show (2:Z) ∣ 4 from ⟨2,by norm_num⟩) _) w
  have a := (reduced_zero (p := 2) _).mpr (by simpa using u)
  rw [map_pow,sq_eq_zero_iff,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at a
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr a

end Pollock.Weights
