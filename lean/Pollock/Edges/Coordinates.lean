module

public import Pollock.Edges.Tags

/-! A trace slice of the order is an ordinary sphere if the trace
    is even. For each odd trace used here the doubled sphere is the
    eight sign choices of (1,1,1). -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Pollock.Even

abbrev Core (k : ℕ) (t : ℤ) := {q : Element // size q = k ∧ tr q = t}
abbrev Pts (m : ℕ) := ↥(Sphere.Points m)

def dilate (d : ℤ) (v : Triple) : Triple := (d*v.1,d*v.2.1,d*v.2.2)

theorem dilate_inj {d : ℤ} (hd : d ≠ 0) : Function.Injective (dilate d) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simp [dilate,hd] at h
  simp [h]

theorem dilate_norm (d : ℤ) (v : Triple) : sq3 (dilate d v) = d^2*sq3 v := by
  simp only [sq3,dilate]
  ring

theorem sphere_mem (v : Triple) (m : ℕ) : v ∈ Sphere.Points m ↔ sq3 v = (m:ℤ) :=
  Sphere.meaning m _ _ _

structure Slice (k : ℕ) (t : ℤ) (m : ℕ) (d : ℤ) : Prop where
  norm_eq : 4*(k:ℤ) = t^2 + d^2*m
  type : (d = 2 ∧ 2 ∣ t) ∨ (d = 1 ∧ t%2 = 1 ∧ m = 3)

namespace Slice
variable {k m : ℕ} {t d : ℤ} (s : Slice k t m d)

include s in
theorem nonzero : d ≠ 0 := by have := s.type;omega

include s in
theorem ok (v : Pts m) : fits t (dilate d v.val) := by
  obtain ⟨⟨a,b,c⟩,h⟩ := v
  dsimp only [dilate,fits]
  rcases s.type with ⟨rfl,h₂⟩|⟨rfl,h₁,rfl⟩
  · omega
  simp only [one_mul]
  obtain ⟨ea,eb,ec⟩ := Based.odd_coords ((sphere_mem _ _).mp h)
  have odd (a : ℤ) (h : a^2 = 1) : a%2 = 1 := by
    have : a = 1 ∨ a = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num [h])
    omega
  have := odd a ea
  have := odd b eb
  have := odd c ec
  omega

include s in
theorem halve (q : Core k t) : ∃ v : Pts m, dilate d v.val = vec q.val := by
  obtain ⟨x,h,e⟩ := q
  have hd := s.nonzero
  have r := norm x
  rw [e,h,s.norm_eq] at r
  have j : ∃ u, dilate d u = vec x := by
    rcases s.type with ⟨rfl,h₂⟩|⟨rfl,_⟩
    · refine ⟨((2*x.b+x.d)/2,(2*x.c+x.d)/2,x.d/2),?_⟩
      unfold tr at e
      simp only [vec,dilate,Prod.mk.injEq]
      omega
    exact ⟨vec x,by simp [dilate]⟩
  obtain ⟨u,hu⟩ := j
  rw [← hu,dilate_norm] at r
  exact ⟨⟨u,(sphere_mem u m).mpr
    (mul_left_cancel₀ (pow_ne_zero _ hd) (add_left_cancel r).symm)⟩,hu⟩

def build (v : Pts m) : Core k t := by
  obtain ⟨a,b⟩ := back (s.ok v)
  refine ⟨decode t (dilate d v.val),?_,a⟩
  apply Int.ofNat_inj.mp
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  rw [norm,a,b,s.norm_eq,dilate_norm,(sphere_mem _ _).mp v.property]

theorem build_vec (v : Pts m) : vec (s.build v).val = dilate d v.val :=
  (back (s.ok v)).2

def coords : Core k t ≃ Pts m :=
  (Equiv.ofBijective s.build (by
    constructor
    · intro v w h
      apply Subtype.ext
      apply dilate_inj s.nonzero
      rw [← s.build_vec,← s.build_vec,h]
    · intro x
      obtain ⟨v,hv⟩ := s.halve x
      exact ⟨v,Subtype.ext (unique_coordinates
        ((s.build v).property.2.trans x.property.2.symm) ((s.build_vec v).trans hv))⟩)).symm

end Slice

theorem oSlice (s : Fin 2) : Slice 1 (2*sgn s) 0 2 :=
  ⟨by fin_cases s <;> decide,Or.inl ⟨rfl,dvd_mul_right ..⟩⟩

theorem tSlice (s : Fin 2) : Slice 1 (sgn s) 3 1 :=
  ⟨by fin_cases s <;> decide,Or.inr ⟨rfl,by fin_cases s <;> decide,rfl⟩⟩

theorem fSlice (s : Fin 2) : Slice 2 (2*sgn s) 1 2 :=
  ⟨by fin_cases s <;> decide,Or.inl ⟨rfl,dvd_mul_right ..⟩⟩

theorem sSlice (s : Fin 2) : Slice 3 (3*sgn s) 3 1 :=
  ⟨by fin_cases s <;> decide,Or.inr ⟨rfl,by fin_cases s <;> decide,rfl⟩⟩

theorem aSlice (k : ℕ) : Slice k 0 k 2 :=
  ⟨by ring,Or.inl ⟨rfl,dvd_zero _⟩⟩

end Pollock.Edges
