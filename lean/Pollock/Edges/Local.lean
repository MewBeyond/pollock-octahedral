module

public import Pollock.Edges.Doubled
public import Pollock.Even.Fixed

/-! A primitive element fixing the unordered edge through l either
    fixes both endpoints or exchanges them. In the second case its
    reduction kills l and has image in l. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Orbit.Split

variable (D : Base) (q : Element) (v : Place)

abbrev L (v : Place) := Line (ZMod v.p)

def mat := image (D v) q

def bar := image (reduce PadicInt.toZMod (D v)) q

def swaps (l : L v) := (∃ z : ℤ_[v.p], IsUnit z ∧ (mat D q v).det = v.p*z) ∧
  kills (bar D q v) l ∧ lands (bar D q v) l

def fixes (l : L v) := (IsUnit (mat D q v).det ∧ stable (bar D q v) l) ∨ swaps D q v l

theorem unit : IsUnit (mat D q v).det ↔ ¬v.p ∣ size q := by
  rw [mat,image_det]
  constructor
  · intro h hd
    have e := (h.map (PadicInt.toZMod : ℤ_[v.p] →+* ZMod v.p)).ne_zero
    rw [map_natCast] at e
    exact e ((ZMod.natCast_eq_zero_iff ..).mpr hd)
  intro h
  exact Lattice.unit_of_residue (by rw [map_natCast]; exact mt (ZMod.natCast_eq_zero_iff ..).mp h)

theorem simple (v : Place) (m : ℕ) :
    (∃ z : ℤ_[v.p], IsUnit z ∧ (m:ℤ_[v.p]) = v.p*z) ↔
      v.p ∣ m ∧ ¬v.p*v.p ∣ m := by
  constructor
  · rintro ⟨z,hz,h⟩
    have he : v.p ∣ m := by
      simpa using Orbit.Hermite.natural (p := v.p) (k := 1) (m := m) (by rw [pow_one];exact ⟨z,h⟩)
    refine ⟨he,?_⟩
    rintro ⟨k,rfl⟩
    push_cast at h
    rw [mul_assoc] at h
    have e := mul_left_cancel₀ (Nat.cast_ne_zero.mpr v.prime.ne_zero) h
    have t := (hz.map (PadicInt.toZMod : ℤ_[v.p] →+* ZMod v.p)).ne_zero
    rw [← e,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at t
    exact t rfl
  rintro ⟨⟨j,rfl⟩,hn⟩
  refine ⟨j,Lattice.unit_of_residue ?_,Nat.cast_mul _ _⟩
  rw [map_natCast,Ne,ZMod.natCast_eq_zero_iff]
  exact fun h => hn (mul_dvd_mul_left _ h)

theorem tr_dvd : diag (bar D q v) = 0 ↔ v.p ∣ (tr q).natAbs := by
  rw [bar,trace_image,ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

theorem trigger (l : L v) (h : fixes D q v l) (hd : v.p ∣ size q) :
    ¬v.p*v.p ∣ size q ∧ v.p ∣ (tr q).natAbs := by
  obtain ⟨he,hk,hl⟩ := h.resolve_left fun e => (unit D q v).mp e.1 hd
  simp only [mat,image_det] at he
  exact ⟨((simple v _).mp he).2,(tr_dvd D q v).mp ((nilpotent _ _ hk).mp hl)⟩

theorem reduce_edge (l : L v) (hs : Squarefree (size q)) (ht : size q ∣ (tr q).natAbs) :
    fixes D q v l ↔ stable (bar D q v) l := by
  constructor
  · rintro (⟨_,h⟩|⟨_,h,_⟩)
    · exact h
    exact ⟨0,(eigen_zero _ _).mpr h⟩
  intro h
  by_cases hd : v.p ∣ size q
  · have t := (tr_dvd D q v).mpr (hd.trans ht)
    have d : (bar D q v).det = 0 := by
      rw [bar,image_det]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
    obtain ⟨z,hz⟩ := h
    have u := (eval_eigen _ _).mp ⟨l,hz⟩
    simp [poly,t,d] at u
    have hk := (eigen_zero _ _).mp (show eigen (bar D q v) l 0 by rwa [u] at hz)
    refine Or.inr ⟨?_,hk,(nilpotent _ _ hk).mpr t⟩
    simp only [mat,image_det]
    exact (simple v _).mpr ⟨hd,Nat.squarefree_iff_prime_squarefree.mp hs _ v.prime⟩
  exact Or.inl ⟨(unit _ _ _).mpr hd,h⟩

end Pollock.Edges
