module

public import Pollock.Rotation
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Factorization.Basic

/-! From a rational quaternion and local integral representatives to the
    required lattice point. The local denominators need only divide s,
    so this includes all imprimitive Hecke translates. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice

def over {R : Type*} [CommRing R] (v : V ℤ) : V R := ⟨v.x,v.y,v.z⟩

def line {R : Type*} [CommRing R] (m : R) (v : V R) :=
  m ∣ di v ∧ m ∣ dj v ∧ m ∣ dk v

/-- D is the rational rotation denominator. Index-s Hecke translation can
    introduce a local denominator d dividing s. The other places use d=1. -/
def Place (D : ℤ) (m s : ℕ) (v : V ℤ) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (d : ℤ_[p]) (z : V ℤ_[p]), d ∣ (s:ℤ_[p]) ∧
    scale (D:ℤ_[p]) z = scale d (over v) ∧ line (m:ℤ_[p]) z

def Seed (N : ℕ) : Prop := ∃ ξ : V ℤ, sqn ξ = N

def FromVector (ξ : V ℤ) (m s : ℕ) : Prop :=
  ∃ (a : ℤ) (w : V ℤ), nrd a w ≠ 0 ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], Place (nrd a w) m s (turn a w ξ) p

/-- Rational conjugation, with an integral representative of the projective
    quaternion. The norm before conjugation is N. -/
def Entry (N m s : ℕ) : Prop :=
  ∃ (ξ : V ℤ) (a : ℤ) (w : V ℤ), sqn ξ = N ∧ nrd a w ≠ 0 ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], Place (nrd a w) m s (turn a w ξ) p

theorem from_all {a b : ℤ} (h : ∀ p : ℕ, ∀ [Fact p.Prime], (a:ℤ_[p]) ∣ b) : a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  have e : ((p^k:ℕ):ℤ) ∣ a := Int.ofNat_dvd_left.mpr hd
  have f := (map_dvd (Int.castRingHom ℤ_[p]) e).trans (h p)
  have g := map_dvd (PadicInt.toZModPow k) f
  simp only [map_intCast,map_natCast,ZMod.natCast_self,
    zero_dvd_iff] at g
  exact Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b (p^k)).mp g)

theorem line_scale {R : Type*} [CommRing R] {m : R} {v : V R}
    (h : line m v) (r : R) : line m (scale r v) := by
  unfold line at *
  have a : di (scale r v) = r*di v := by simp only [di,scale];ring
  have b : dj (scale r v) = r*dj v := by simp only [dj,scale];ring
  have c : dk (scale r v) = r*dk v := by simp only [dk,scale];ring
  rw [a,b,c]
  exact ⟨h.1.mul_left _,h.2.1.mul_left _,h.2.2.mul_left _⟩

theorem local_clear {D : ℤ} {m s p : ℕ} [Fact p.Prime] {v : V ℤ}
    (h : Place D m s v p) :
    ∃ y : V ℤ_[p], scale (D:ℤ_[p]) y = over (scale (s:ℤ) v) ∧ line (m:ℤ_[p]) y := by
  obtain ⟨d,z,⟨r,hr⟩,e,t⟩ := h
  refine ⟨scale r z,?_,line_scale t r⟩
  have g : scale (D:ℤ_[p]) (scale r z) = scale r (scale D z) := by
    apply extV <;> simp only [scale] <;> ring
  rw [g,e]
  apply extV <;> simp only [scale,over,Int.cast_mul,Int.cast_natCast,hr] <;> ring

theorem global_clear {D : ℤ} {m s : ℕ} {v : V ℤ} (hn : D ≠ 0)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], Place D m s v p) :
    ∃ z : V ℤ, scale D z = scale (s:ℤ) v ∧ line (m:ℤ) z := by
  have hx : D ∣ (scale (s:ℤ) v).x := by
    apply from_all
    intro p _
    obtain ⟨y,e,_⟩ := local_clear (h p)
    exact ⟨y.x,(congrArg V.x e).symm⟩
  have hy : D ∣ (scale (s:ℤ) v).y := by
    apply from_all
    intro p _
    obtain ⟨y,e,_⟩ := local_clear (h p)
    exact ⟨y.y,(congrArg V.y e).symm⟩
  have hz : D ∣ (scale (s:ℤ) v).z := by
    apply from_all
    intro p _
    obtain ⟨y,e,_⟩ := local_clear (h p)
    exact ⟨y.z,(congrArg V.z e).symm⟩
  obtain ⟨x,ex⟩ := hx
  obtain ⟨y,ey⟩ := hy
  obtain ⟨z,ez⟩ := hz
  let t : V ℤ := ⟨x,y,z⟩
  have eq : scale D t = scale (s:ℤ) v := extV ex.symm ey.symm ez.symm
  have good (p : ℕ) [Fact p.Prime] : line (m:ℤ_[p]) (over t) := by
    obtain ⟨u,e,f⟩ := local_clear (h p)
    rw [← eq] at e
    have nz : (D:ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hn
    have he : u = over t := by
      apply extV <;> apply mul_left_cancel₀ nz
      · simpa only [scale,over,Int.cast_mul] using congrArg V.x e
      · simpa only [scale,over,Int.cast_mul] using congrArg V.y e
      · simpa only [scale,over,Int.cast_mul] using congrArg V.z e
    exact he ▸ f
  refine ⟨t,eq,from_all ?_,from_all ?_,from_all ?_⟩
  · intro p _; simpa [over,di] using (good p).1
  · intro p _; simpa [over,dj] using (good p).2.1
  · intro p _; simpa [over,dk] using (good p).2.2

theorem integral {N m s : ℕ} (h : Entry N m s) :
    ∃ v : V ℤ, sqn v = (N:ℤ)*s^2 ∧ line (m:ℤ) v := by
  obtain ⟨ξ,a,w,e,hn,h⟩ := h
  obtain ⟨v,hv,d⟩ := global_clear hn h
  refine ⟨v,?_,d⟩
  have sq (r : ℤ) (t : V ℤ) : sqn (scale r t) = r^2*sqn t := by
    simp only [sqn,scale]
    ring
  have he := congrArg sqn hv
  rw [sq,sq,turn_norm,e] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination he

theorem odd {m : ℕ} (q : Shape m) (h : Entry (2*q.A*q.t) (2*q.A) q.s) : OrbitWitness q := by
  obtain ⟨v,e,b⟩ := integral h
  push_cast at e b
  exact ⟨v,e,b⟩

end Pollock.Orbit
