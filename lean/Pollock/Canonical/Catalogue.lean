module

public import Pollock.Canonical.Dyadic

/-! The local tests determine a unique compact group for each level.
    A construction of a catalogue proves these requirements are inhabited. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Hurwitz Edges Circuit
variable {m : ℕ} (D : Base)

def axis (v : Place) := if h : v.p ∣ 7410 then (choose_line D v h).choose else (none : Edges.L v)

theorem aligned_axis (v : Place) (h : v.p ∣ 7410) : aligned D v (axis D v) := by
  rw [axis,dite_eq_left h]
  exact (choose_line D v h).choose_spec

def oddGroup (m : ℕ) (v : Place) : Subgroup (Rot v.p) :=
  if v.p ∣ m then localEdge (D v) (axis D v) else integralGroup v.p

def standardAt (m p : ℕ) [Fact p.Prime] : Subgroup (Rot p) :=
  if h : p%2=1 then
    oddGroup D m ⟨p,Fact.out,h⟩
  else by
    have eq := ((Fact.out : p.Prime).eq_two_or_odd).resolve_right h
    subst p
    exact dyadic m

theorem standard_two (m : ℕ) : standardAt D m 2 = dyadic m := rfl

theorem standard_odd (v : Place) (m : ℕ) : standardAt D m v.p =
    if v.p ∣ m then localEdge (D v) (axis D v) else integralGroup v.p := by
  rw [standardAt,dite_eq_left v.odd,oddGroup]

theorem standard_test (hm : m ∣ 7410) (v : Place) (u : Rot v.p) :
    u ∈ standardAt D m v.p ↔
      ∃ r : Turn v.p, u = r.act ∧ (Edge.Vertex m r ∨ Edge.Switch m r) := by
  rw [standard_odd]
  split
  · rename_i h
    exact odd_test (aligned_axis D v (h.trans hm)) h u
  rename_i h
  simp only [Edge.Vertex,Edge.Switch,h,false_implies,and_true,false_and,or_false]
  rfl

def catalogue (hm : m ∣ 7410) : Catalogue m where
  U := standardAt D m
  odd p _ h u := (standard_test D hm ⟨p,Fact.out,h⟩ u).mp
  dyadic u := (dyadic_test m u).mp
  odd_in p _ h r t := (standard_test D hm ⟨p,Fact.out,h⟩ _).mpr ⟨r,rfl,t⟩
  dyadic_in r t := (dyadic_test m _).mpr ⟨r,rfl,t⟩

variable (C : Catalogue m)

theorem level_two : C.U 2 = dyadic m := by
  ext u
  rw [dyadic_test]
  exact ⟨C.dyadic u,by rintro ⟨r,rfl,h⟩;exact C.dyadic_in r h⟩

theorem level_odd (hm : m ∣ 7410) (v : Place) : C.U v.p =
    if v.p ∣ m then localEdge (D v) (axis D v) else integralGroup v.p := by
  rw [← standard_odd]
  ext u
  rw [standard_test D hm v]
  exact ⟨C.odd _ v.odd u,by rintro ⟨r,rfl,h⟩;exact C.odd_in _ v.odd r h⟩

theorem integral_iff (hm : m ∣ 7410) (x : Ad) : x ∈ U C ↔
    (2 ∣ m → parity x 0 = 0) ∧
    (∀ v : Place, ¬v.p ∣ m → evalAt v.p x ∈ integralGroup v.p) ∧
    ∀ v : Place, v.p ∣ m → evalAt v.p x ∈ localEdge (D v) (axis D v) := by
  rw [inU]
  constructor
  · intro h
    refine ⟨(dyadic_iff _ _).mp (level_two C ▸ h 2),fun v d => ?_,fun v d => ?_⟩
    · simpa only [level_odd D C hm v,ite_eq_right d] using h v.p
    simpa only [level_odd D C hm v,ite_eq_left d] using h v.p
  rintro ⟨a,b,c⟩ p hp
  rcases hp.out.eq_two_or_odd with rfl|h
  · rwa [level_two,dyadic_iff]
  let v : Place := ⟨p,hp.out,h⟩
  change evalAt v.p x ∈ C.U v.p
  rw [level_odd D C hm v]
  split
  · exact c v ‹_›
  exact b v ‹_›

end Pollock.Canonical
