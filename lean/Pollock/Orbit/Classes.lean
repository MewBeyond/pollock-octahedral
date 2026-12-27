module

public import Pollock.Orbit.Transport

/-! Class representatives as families of local actions. We only need the
    forward implication from a double coset equality. No discreteness or
    approximation assertion is built into the definition of an action. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice

structure Action where
  run (p : ℕ) [Fact p.Prime] : Equiv.Perm (V ℚ_[p])

instance : One Action where
  one := ⟨fun _ => 1⟩

instance : Mul Action where
  mul t h := ⟨fun p => t.run p*h.run p⟩

structure Representative where
  a : ℤ
  w : V ℤ
  nonzero : nrd a w ≠ 0

variable {m s p : ℕ} [Fact p.Prime]

theorem Representative.nz (g : Representative) (p : ℕ) [Fact p.Prime] :
    nrd (g.a:ℚ_[p]) (over g.w) ≠ 0 := by
  rw [← int_norm]
  exact Int.cast_ne_zero.mpr g.nonzero

def Representative.motion (g : Representative) : Action :=
  ⟨fun p => rotation _ _ (g.nz p)⟩

def move (v : Valid m s) (i : Translations s) : Action :=
  ⟨fun p => Translations.step v.pos v.odd i p⟩

def Fixes (t : Action) (ξ : V ℤ) :=
  ∀ p : ℕ, ∀ [Fact p.Prime], t.run p (over ξ) = over ξ

def Aligned (h : Action) (ξ : V ℤ) (m : ℕ) :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∃ y : V ℤ_[p], Local m y ∧ h.run p (raiseV y) = over ξ

structure Compact (m : ℕ) where
  U (p : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (V ℚ_[p]))
  linear (p : ℕ) [Fact p.Prime] : ∀ u ∈ U p, ∀ (r : ℚ_[p]) (y : V ℚ_[p]),
    u (scale r y) = scale r (u y)
  lattice (p : ℕ) [Fact p.Prime] : ∀ u ∈ U p, ∀ y : V ℤ_[p], Local m y →
    ∃ z : V ℤ_[p], Local m z ∧ u (raiseV y) = raiseV z

def Compact.same (C : Compact m) (x y : Action) : Prop :=
  ∃ g : Representative, ∀ p : ℕ, ∀ [Fact p.Prime],
    ∃ u ∈ C.U p, g.motion.run p*x.run p = y.run p*u

theorem Representative.clear (g : Representative) (ξ : V ℤ)
    (d : ℤ_[p]) (z : V ℤ_[p]) (h : scale (d:ℚ_[p]) (g.motion.run p (over ξ)) = raiseV z) :
    scale (↑(nrd g.a g.w):ℤ_[p]) z = scale d (over (turn g.a g.w ξ)) := by
  apply raise_inj
  rw [raise_scale,raise_scale,← h,PadicInt.coe_intCast,int_norm,interchange,raise_over,int_turn]
  exact congrArg (scale (d:ℚ_[p])) (scaled _ _ (g.nz p) (over ξ))

theorem recover_place (C : Compact m) (v : Valid m s) (g : Representative)
    {t h : Action} {ξ : V ℤ} (tf : Fixes t ξ) (aligned : Aligned h ξ m)
    (i : Translations s) (u : Equiv.Perm (V ℚ_[p])) (hu : u ∈ C.U p)
    (rel : g.motion.run p*((t*h)*move v i).run p = (1:Action).run p*u) :
    Place (nrd g.a g.w) m s (turn g.a g.w ξ) p := by
  obtain ⟨y,hy,ey⟩ := aligned p
  obtain ⟨d,z,dv,hz,ez⟩ := Translations.clear_step v i y hy
  obtain ⟨w,hw,ew⟩ := C.lattice p u hu z hz
  refine ⟨d,w,dv,g.clear ξ d w ?_,(local_iff v.level w).mp hw⟩
  change g.motion.run p * (t.run p * h.run p * Translations.step v.pos v.odd i p) = 1*u at rel
  rw [one_mul] at rel
  rw [← ew,← ez,C.linear p u hu,← rel]
  have cancel (f : Equiv.Perm (V ℚ_[p])) (x) : f (f⁻¹ x) = x := f.apply_symm_apply x
  simp only [Equiv.Perm.mul_apply,cancel,ey,tf p]

theorem recover (C : Compact m) (v : Valid m s) {t h : Action} {ξ : V ℤ}
    (tf : Fixes t ξ) (aligned : Aligned h ξ m) (i : Translations s)
    (rel : C.same ((t*h)*move v i) 1) : FromVector ξ m s := by
  obtain ⟨g,he⟩ := rel
  refine ⟨g.a,g.w,g.nonzero,?_⟩
  intro p _
  obtain ⟨u,hu,r⟩ := he p
  exact recover_place C v g tf aligned i u hu r

end Pollock.Orbit
