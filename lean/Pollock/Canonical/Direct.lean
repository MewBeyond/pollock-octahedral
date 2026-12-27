module

public import Pollock.Canonical.Assembly
public import Pollock.Canonical.Slices

/-! The first projection. The fiber is exactly the tuple of odd residue
    lines and, when imposed, the parity direction. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz Stabilizer
variable {A m r : ℕ} (D : Base) (L : Level m A r) (C : Catalogue m)
  (hm : m ∣ 7410)

def Slice.rekey {B B' : Type} {S T : Subgroup Ad} (F : Slice S T B) (e : B ≃ B') :
    Slice S T B' where
  atKey b := F.atKey (e.symm b)
  mem b := F.mem _
  covers k h := by
    obtain ⟨b,t,u⟩ := F.covers k h
    exact ⟨e b,by simpa only [e.symm_apply_apply],fun i a => e.symm_apply_eq.mp (u _ a)⟩

def outgoing (i : Fin r) (lines : Lines A) :=
  assemble L.divides (onTwo_mem (L.tag i)) (w := fun v d =>
    shiftLine (D v) (axis D v) (lines v d)) (fun _ _ => unit_local (shift_mem _ _ _))

theorem outward (i : Fin r) (l : Lines A) : outgoing D L i l ∈ K := by
  apply inK_odd.mpr
  intro v
  unfold outgoing
  by_cases d : v.p ∣ A
  · rw [inside _ _ _ v d]
    exact shift_mem _ _ _
  rw [outside _ _ _ v d]
  exact (integralGroup _).one_mem

theorem out_tag (i : Fin r) (l : Lines A) : parity (outgoing D L i l) 0 = L.tag i :=
  onTwo_spec (at_two ..)

theorem out_line (i : Fin r) (l : Lines A) (v : Place) (d : v.p ∣ A) :
    evalAt v.p (outgoing D L i l) • there (D v) (axis D v) = there (D v) (l v d) := by
  rw [outgoing,inside _ _ _ v d]
  exact shift_spec _ _ _

theorem parity_cancel (x k : Ad) (j : Fin 3) :
    parity (x⁻¹*k) j = j ↔ parity k j = parity x j := by
  rw [map_mul,map_inv,Equiv.Perm.mul_apply]
  exact Equiv.symm_apply_eq _

include hm in
theorem match_out (i : Fin r) (l : Lines A) (k : Ad) (h : k ∈ K) :
    (outgoing D L i l)⁻¹ * k ∈ U C ↔
      (2 ∣ m → parity k 0 = L.tag i) ∧
      ∀ v d, evalAt v.p k • there (D v) (axis D v) = there (D v) (l v d) := by
  rw [conditions D L C hm]
  have a := inK_odd.mp (K.mul_mem (K.inv_mem (outward D L i l)) h)
  rw [parity_cancel,out_tag,and_iff_right (show ∀ v : Place, ¬v.p ∣ A →
    evalAt v.p ((outgoing D L i l)⁻¹*k) ∈ integralGroup v.p from fun v _ => a v)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply forall_congr'
  intro d
  rw [stays _ _ (a v),map_mul,map_inv,mul_smul,inv_smul_eq_iff,out_line D L i l v d]

include hm in
def direct : Slice K (U C) (Directions A r) := by
  refine Slice.rekey (B := Fin r × Lines A) ⟨fun b => outgoing D L b.1 b.2,
    fun b => outward D L b.1 b.2,?_⟩ (keys L.divides r)
  intro k h
  obtain ⟨i,a,t⟩ := L.tags (parity k 0)
  have f (v : Place) (_ : v.p ∣ A) := neighbors (D v) (axis D v) _ (inK_odd.mp h v)
  let l : Lines A := fun v d => (f v d).exists.choose
  refine ⟨(i,l),(match_out D L C hm i l k h).mpr ⟨a,fun v d => (f v d).exists.choose_spec⟩,?_⟩
  rintro ⟨j,s⟩ e
  obtain ⟨b,c⟩ := (match_out D L C hm j s k h).mp e
  exact Prod.ext (t _ b) (funext fun v => funext fun d =>
    (f v d).unique (c v d) (f v d).exists.choose_spec)

end Pollock.Canonical
