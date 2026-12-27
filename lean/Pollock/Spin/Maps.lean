module

public import Pollock.Spin.Norm

/-! Change of scalar field, lattice images, and change of orientation. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {K L : Type*} [Field K] [Field L] {B C : A K} {a : K}

theorem SpinNorm.map [CharZero L] (h : SpinNorm B a) (f : K →+* L) :
    SpinNorm (f.mapMatrix B) (f a) := by
  obtain ⟨ha,q,rfl,rfl⟩ := h.lift
  let r : ℍ[L] := ⟨f q.re,f q.imI,f q.imJ,f q.imK⟩
  have eq : normSq r = f (normSq q) := by simp [r,normSq_def']
  refine lift_iff.mpr ⟨(map_ne_zero f).mpr ha,r,eq,?_⟩
  rw [rot,rot,eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator,r,RingHom.mapMatrix_apply,map_ofNat]

def moved (B : A K) (S : Set (E K)) := B.mulVec '' S

theorem moved_one (S : Set (E K)) : moved 1 S = S := by
  simp [moved]

theorem moved_mul (B C : A K) (S : Set (E K)) :
    moved (B*C) S = moved B (moved C S) := by
  rw [moved,moved,moved,Set.image_image]
  exact congrArg (fun f => f '' S) (funext fun x => (mulVec_mulVec x B C).symm)

theorem Proper.right (h : Proper B) : B * Bᵀ = 1 := mul_eq_one_comm.mp h.1

theorem Proper.transpose (h : Proper B) : Proper Bᵀ :=
  ⟨by rw [transpose_transpose,h.right],by rw [det_transpose,h.2]⟩

theorem Proper.stable (h : Proper B) {S : Set (E K)}
    (a : ∀ x ∈ S, B *ᵥ x ∈ S) (b : ∀ x ∈ S, Bᵀ *ᵥ x ∈ S) :
    moved B S = S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact a x hx
  exact fun x hx => ⟨_,b x hx,by rw [mulVec_mulVec,h.right,one_mulVec]⟩

theorem Proper.stable_inverse (h : Proper B) {S : Set (E K)} (e : moved B S = S) :
    moved Bᵀ S = S := by
  calc
    _ = moved Bᵀ (moved B S) := by rw [e]
    _ = S := by rw [← moved_mul,h.1,moved_one]

theorem orient (h : Bᵀ*B = 1) {S : Set (E K)} (neg : ∀ x ∈ S, -x ∈ S) :
    ∃ C : A K, Proper C ∧ moved C S = moved B S := by
  have e := congrArg Matrix.det h
  rw [det_mul,det_transpose,det_one,mul_self_eq_one_iff] at e
  rcases e with u|u
  · exact ⟨B,⟨h,u⟩,rfl⟩
  refine ⟨-B,⟨by rw [transpose_neg,neg_mul_neg,h],?_⟩,?_⟩
  · rw [det_neg,u,Fintype.card_fin]
    norm_num
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨-x,neg _ hx,by rw [Matrix.mulVec_neg,neg_mulVec]⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨-x,neg _ hx,by rw [Matrix.mulVec_neg,neg_mulVec,neg_neg]⟩

end Pollock.Spin
