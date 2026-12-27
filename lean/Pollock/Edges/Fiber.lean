module

public import Pollock.Edges.Scalar

/-! Eigenline labels for all nonidentity fibers, including trace zero,
    negative trace, the prime in the norm and a repeated eigenvalue. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Even.Based

variable {A : ℕ} {q : Element} (D : Base)

theorem root_iff (h : admissible A q) (v : Place) (z : ZMod v.p) :
    z ∈ roots (size q) (tr q).natAbs v.p ↔
    z*z - ((tr q).natAbs:ZMod v.p)*z + size q = 0 := by
  by_cases hd : v.p ∣ size q
  · rw [exchanged hd,(ZMod.natCast_eq_zero_iff ..).mpr hd,
      (ZMod.natCast_eq_zero_iff ..).mpr (hd.trans h.2)]
    simp
  exact characteristic hd _

def spectrum (h : admissible A q) (v : Place) :
    Roots (bar D q v) ≃ ↥(roots (size q) (tr q).natAbs v.p) := by
  by_cases ht : tr q = ((tr q).natAbs:ℤ)
  · apply Equiv.subtypeEquiv (Equiv.refl (ZMod v.p))
    intro z
    rw [Equiv.refl_apply,root_iff h,poly,bar,trace_image,image_det,ht,Int.cast_natCast,Int.natAbs_natCast]
  have ht := (Int.natAbs_eq_iff.mp (rfl : (tr q).natAbs = (tr q).natAbs)).resolve_left ht
  apply Equiv.subtypeEquiv (Equiv.neg (ZMod v.p))
  intro z
  change poly (bar D q v) z = 0 ↔ -z ∈ _
  rw [root_iff h,poly,bar,trace_image,image_det,ht,Int.cast_neg,Int.cast_natCast,
    Int.natAbs_neg,Int.natAbs_natCast]
  ring_nf

abbrev Compatible (D : Base) (q : Element) (A : ℕ) := {t : Tuples A // directions D q t}

def separate : Compatible D q A ≃
    (Fin (flag A 3) → Stable (bar D q p3)) ×
    (Fin (flag A 5) → Stable (bar D q p5)) ×
    (Fin (flag A 13) → Stable (bar D q p13)) ×
    (Fin (flag A 19) → Stable (bar D q p19)) where
  toFun t := (fun i => ⟨t.val.1 i,t.property.1 i⟩,
    fun i => ⟨t.val.2.1 i,t.property.2.1 i⟩,fun i => ⟨t.val.2.2.1 i,t.property.2.2.1 i⟩,
    fun i => ⟨t.val.2.2.2 i,t.property.2.2.2 i⟩)
  invFun t := ⟨(fun i => (t.1 i).val,fun i => (t.2.1 i).val,fun i => (t.2.2.1 i).val,
    fun i => (t.2.2.2 i).val),fun i => (t.1 i).property,fun i => (t.2.1 i).property,
    fun i => (t.2.2.1 i).property,fun i => (t.2.2.2 i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def lineLabels (ha : A ∣ 3705) (h : admissible A q) (ht : ¬trivial q) (v : Place) :
    (Fin (flag A v.p) → Stable (bar D q v)) ≃
    (Fin (flag A v.p) → ↥(roots (size q) (tr q).natAbs v.p)) :=
  Equiv.arrowCongr (Equiv.refl _) ((eigenlines _ (nonscalar ha h ht D v)).trans (spectrum D h v))

def fixedLabels (ha : A ∣ 3705) (h : admissible A q) (ht : ¬trivial q) :
    Compatible D q A ≃ Fixed A (size q) (tr q).natAbs :=
  (separate D).trans ((lineLabels D ha h ht p3).prodCongr <|
    (lineLabels D ha h ht p5).prodCongr <|
    (lineLabels D ha h ht p13).prodCongr (lineLabels D ha h ht p19))

def identityLabels (h : trivial q) : Compatible D q A ≃ Tuples A :=
  Equiv.subtypeUnivEquiv fun _ => ⟨fun _ => scalar _ (identity h D _) _,
    fun _ => scalar _ (identity h D _) _,fun _ => scalar _ (identity h D _) _,
    fun _ => scalar _ (identity h D _) _⟩

end Pollock.Edges
