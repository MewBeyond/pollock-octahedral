module

public import Pollock.Orbit.Compositions

/-! Represent orbit points by tuples of rotations equal to the identity
    off finitely many primes. Retain the order of multiplication. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Alignment
namespace Action

theorem ext {x y : Action} (h : ∀ (p : ℕ) [Fact p.Prime], x.run p = y.run p) : x = y := by
  cases x
  cases y
  congr 1
  funext p f
  exact h p

theorem run_mul (x y : Action) (p : ℕ) [Fact p.Prime] :
    (x*y).run p = x.run p * y.run p := rfl

theorem run_one (p : ℕ) [Fact p.Prime] : (1 : Action).run p = 1 := rfl

instance : Monoid Action where
  mul_assoc a b c := ext fun p _ => mul_assoc (a.run p) (b.run p) (c.run p)
  one_mul a := ext fun p _ => one_mul (a.run p)
  mul_one a := ext fun p _ => mul_one (a.run p)

def Restricted (x : Action) :=
  (∀ p : ℕ, ∀ [Fact p.Prime], ∃ r : Turn p, x.run p = r.act) ∧
    ∃ k : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], k < p → x.run p = 1

theorem trivial : Restricted 1 :=
  ⟨fun _ _ => ⟨_, Turn.identity_act.symm⟩,0,fun _ _ _ => rfl⟩

theorem Restricted.mul {x y : Action} (a : Restricted x) (b : Restricted y) :
    Restricted (x*y) := by
  constructor
  · intro p _
    obtain ⟨r,h⟩ := a.1 p
    obtain ⟨t,e⟩ := b.1 p
    exact ⟨r.compose t,by rw [run_mul,h,e,Turn.act_compose]⟩
  obtain ⟨k,h⟩ := a.2
  obtain ⟨l,e⟩ := b.2
  exact ⟨max k l,fun p _ g => by rw [run_mul,h p (by omega),e p (by omega),mul_one]⟩

theorem aligned (ξ : V ℤ) {m : ℕ} (hm : m ∣ 7410) :
    Restricted (align ξ m) := by
  constructor
  · intro p _
    unfold align
    dsimp
    split
    · exact ⟨_,rfl⟩
    exact ⟨_,Turn.identity_act.symm⟩
  exact ⟨7410, fun p _ h => away _ fun e => h.not_ge (Nat.le_of_dvd (by decide) (e.trans hm))⟩

theorem translation {m s : ℕ} (v : Valid m s) (i : Translations s) :
    Restricted (move v i) := by
  constructor
  · intro p _
    change ∃ r : Turn p, Translations.step v.pos v.odd i p = r.act
    unfold Translations.step
    split
    · rename_i h
      exact ⟨⟨Translations.scalar i v.pos v.odd h,Translations.vector i v.pos v.odd h,
        by rw [Translations.norm];exact pow_ne_zero _ (Nat.cast_ne_zero.mpr
          (Fact.out : p.Prime).ne_zero)⟩,rfl⟩
    exact ⟨_,Turn.identity_act.symm⟩
  refine ⟨s,fun p _ h => ?_⟩
  have hp : ¬p ∣ s := fun e => h.not_ge (Nat.le_of_dvd v.pos e)
  simp [move,Translations.step,hp]

end Action

end Pollock.Orbit
