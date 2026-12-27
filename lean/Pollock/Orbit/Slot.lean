module

public import Pollock.Orbit.Reindex
public import Pollock.Orbit.Relations

/-! Insert one local motion and compare its neighbors after a change
    of representative at the same place. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Alignment Split Action
variable {p q m : ℕ} [Fact p.Prime] [Fact q.Prime]

def slot (u : Equiv.Perm (V ℚ_[p])) : Action :=
  ⟨fun r => if h : r = p then by subst r;exact u else 1⟩

theorem center (u : Equiv.Perm (V ℚ_[p])) : (slot u).run p = u := by
  simp [slot]

theorem off_center (u : Equiv.Perm (V ℚ_[p])) (h : q ≠ p) :
    (slot u).run q = 1 := by simp [slot,h]

theorem single (r : Turn p) : Restricted (slot r.act) := by
  constructor
  · intro l _
    by_cases h : l = p
    · subst l;exact ⟨r,center _⟩
    exact ⟨_,(off_center _ h).trans Turn.identity_act.symm⟩
  exact ⟨p,fun _ _ h => off_center _ h.ne'⟩

theorem inside_slot {C : Compact m} {u} (h : u ∈ C.U p) :
    ∀ l : ℕ, ∀ [Fact l.Prime], (slot u).run l ∈ C.U l := by
  intro l _
  by_cases e : l = p
  · subst l;rwa [center]
  rw [off_center _ e]
  exact (C.U _).one_mem

def hop (D : Data ℤ_[p]) (i : Index p) := slot (Reindex.arrow D i)

theorem restricted_hop (D : Data ℤ_[p]) (i : Index p) : Restricted (hop D i) :=
  single (D.asTurn _ (Reindex.live i))

theorem shuffle (D : Data ℤ_[p]) (C : Catalogue m) (hm : m ∣ 7410)
    (ho : p%2=1) (hn : ¬p ∣ m) {x y : Action} (a : (C.compact hm).same x y) :
    ∃ σ : Equiv.Perm (Index p), ∀ i, (C.compact hm).same (x*hop D i) (y*hop D (σ i)) := by
  obtain ⟨g,h⟩ := a
  obtain ⟨u,b,r⟩ := h p
  obtain ⟨σ,e⟩ := Reindex.exchange D C ho hn u b
  refine ⟨σ,fun i => ⟨g,fun l _ => ?_⟩⟩
  by_cases z : l = p
  · subst l
    obtain ⟨w,hw,k⟩ := e i
    refine ⟨_,hw,?_⟩
    rw [run_mul,run_mul,hop,hop,center,center,← mul_assoc,r,mul_assoc,k,mul_assoc]
  obtain ⟨w,hw,k⟩ := h l
  exact ⟨_,hw,by rw [run_mul,run_mul,hop,hop,off_center _ z,off_center _ z,mul_one,mul_one,k]⟩

end Pollock.Orbit
