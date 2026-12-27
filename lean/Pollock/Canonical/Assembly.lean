module

public import Pollock.Canonical.Level

/-! Embed independent local choices as actual finite adeles.
    No compatibility at infinitely many places is presumed. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz
variable {A : ℕ} (t : Rot 2) (w : Marks A (fun v => Rot v.p))

def bundle : Action where
  run p _ :=
    if h : p%2 = 1 then
      let v : Place := ⟨p,Fact.out,h⟩
      if d : p ∣ A then w v d else 1
    else by
      have eq := ((Fact.out : p.Prime).eq_two_or_odd).resolve_right h
      subst p
      exact t

theorem value_two : (bundle t w).run 2 = t := rfl

theorem value_odd (v : Place) :
    (bundle t w).run v.p = if d : v.p ∣ A then w v d else 1 := by
  simp only [bundle,dite_eq_left v.odd]

variable {t w} (ha : A ∣ 3705) (ht : t ∈ localGroup 2)
    (hw : ∀ v d, w v d ∈ localGroup v.p)

include ha ht hw in
theorem finite_bundle : (bundle t w).Restricted := by
  constructor
  · intro p hp
    rcases hp.out.eq_two_or_odd with rfl|h
    · rw [value_two];exact ht
    let v : Place := ⟨p,hp.out,h⟩
    rw [value_odd _ _ v]
    split
    · exact hw v ‹_›
    exact (localGroup _).one_mem
  refine ⟨3705,fun p hp e => ?_⟩
  rcases hp.out.eq_two_or_odd with rfl|h
  · omega
  let v : Place := ⟨p,hp.out,h⟩
  have n : ¬v.p ∣ A := fun k => e.not_ge (Nat.le_of_dvd (by decide) (k.trans ha))
  rw [value_odd _ _ v,dite_eq_right n]

def assemble := fromTuple (bundle t w) (finite_bundle ha ht hw)

theorem at_two : evalAt 2 (assemble ha ht hw) = t := value_two t w

theorem inside (v : Place) (d : v.p ∣ A) :
    evalAt v.p (assemble ha ht hw) = w v d := by
  change (bundle t w).run v.p = _
  rw [value_odd,dite_eq_left d]

theorem outside (v : Place) (d : ¬v.p ∣ A) :
    evalAt v.p (assemble ha ht hw) = 1 := by
  change (bundle t w).run v.p = _
  rw [value_odd,dite_eq_right d]

theorem inK_odd {x : Ad} : x ∈ K ↔ ∀ v : Place, evalAt v.p x ∈ integralGroup v.p :=
  inK.trans ⟨fun k v => k _ v.odd,fun k p hp h => k ⟨p,hp.out,h⟩⟩

end Pollock.Canonical
