module

public import Pollock.Spin.Decomposition

/-! Spinor norm by reflection words and by a quaternion lift.
    The equivalence includes independence of the decomposition. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {K : Type*} [Field K] {B C : A K} {a b : K}

def SpinNorm (B : A K) (a : K) :=
  ∃ w : K, Word B w ∧ ∃ c : K, c ≠ 0 ∧ a = c^2*w

theorem Word.norm (h : Word B a) : SpinNorm B a :=
  ⟨a,h,1,one_ne_zero,by rw [one_pow,one_mul]⟩

theorem SpinNorm.lift (h : SpinNorm B a) :
    a ≠ 0 ∧ ∃ q : ℍ[K], normSq q = a ∧ rot q = B := by
  obtain ⟨w,e,c,hc,rfl⟩ := h
  obtain ⟨ne,q,hq,f⟩ := e.lift
  exact ⟨mul_ne_zero (pow_ne_zero 2 hc) ne,c • q,
    by rw [normSq_smul,hq],by rw [rot_smul hc,f]⟩

theorem SpinNorm.proper (h : SpinNorm B a) : Proper B := by
  obtain ⟨ha,q,e,rfl⟩ := h.lift
  exact Spin.proper (by rwa [e])

theorem SpinNorm.mul (h : SpinNorm B a) (k : SpinNorm C b) : SpinNorm (B*C) (a*b) := by
  obtain ⟨x,e,c,hc,rfl⟩ := h
  obtain ⟨y,f,d,hd,rfl⟩ := k
  exact ⟨x*y,e.join f,c*d,mul_ne_zero hc hd,by ring⟩

theorem SpinNorm.change (h : SpinNorm B a) {c : K} (hc : c ≠ 0) :
    SpinNorm B (c^2*a) := by
  obtain ⟨x,e,d,hd,rfl⟩ := h
  exact ⟨x,e,c*d,mul_ne_zero hc hd,by ring⟩

theorem norm_one : SpinNorm (1 : A K) 1 := Word.empty.norm

variable [CharZero K]

theorem SpinNorm.independent (h : SpinNorm B a) (k : SpinNorm B b) :
    ∃ c : K, c ≠ 0 ∧ a = c^2*b := by
  obtain ⟨ha,x,rfl,hx⟩ := h.lift
  obtain ⟨hb,y,rfl,hy⟩ := k.lift
  obtain ⟨c,hc,e⟩ := same_rotation ha hb (hx.trans hy.symm)
  exact ⟨c,hc,by rw [e,normSq_smul]⟩

theorem quaternion {q : ℍ[K]} (h : normSq q ≠ 0) : SpinNorm (rot q) (normSq q) := by
  obtain ⟨w,u⟩ := decomposition (proper h)
  obtain ⟨hw,y,e,f⟩ := u.lift
  obtain ⟨c,hc,t⟩ := same_rotation h (by rwa [e]) f.symm
  exact ⟨w,u,c,hc,by rw [t,normSq_smul,e]⟩

theorem lift_iff : SpinNorm B a ↔ a ≠ 0 ∧ ∃ q : ℍ[K], normSq q = a ∧ rot q = B := by
  refine ⟨SpinNorm.lift,?_⟩
  rintro ⟨h,q,rfl,rfl⟩
  exact quaternion h

theorem Proper.exists_norm (h : Proper B) : ∃ c, SpinNorm B c := by
  obtain ⟨w,e⟩ := decomposition h
  exact ⟨w,e.norm⟩

theorem SpinNorm.inverse (h : SpinNorm B a) : SpinNorm Bᵀ a⁻¹ := by
  obtain ⟨ha,q,e,rfl⟩ := h.lift
  have hs : normSq (star q) ≠ 0 := by rwa [normSq_star,e]
  have t := (quaternion hs).change (inv_ne_zero ha)
  rw [rot_star,normSq_star,e,sq,mul_assoc,inv_mul_cancel₀ ha,mul_one] at t
  exact t

end Pollock.Spin
