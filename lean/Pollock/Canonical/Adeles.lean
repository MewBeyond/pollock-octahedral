module

public import Pollock.Orbit.Relations
public import Pollock.Orbit.Dictionary

/-! Finite adeles of the projective Hamilton group, acting by rotations.
    At each place one may scale a representative to integral coefficients. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Pollock.Lattice
variable {p m : ℕ} [Fact p.Prime]

instance : Group Action where
  inv x := ⟨fun q => (x.run q)⁻¹⟩
  inv_mul_cancel x := Action.ext fun q _ => inv_mul_cancel (x.run q)

theorem run_inv (x : Action) (p : ℕ) [Fact p.Prime] : (x⁻¹).run p = (x.run p)⁻¹ := rfl

def conjugate (r : Turn p) : Turn p := ⟨-r.a,r.w,by rw [opposite];exact r.nz⟩

theorem conjugate_act (r : Turn p) : (conjugate r).act = r.act⁻¹ := by
  apply Equiv.ext
  intro x
  change scale (nrd (↑(-r.a):ℚ_[p]) _)⁻¹ (turn _ _ _) = scale (nrd _ _)⁻¹ (turn _ _ _)
  simp only [conjugate,PadicInt.coe_neg,opposite]

theorem product_norm (r t : Turn p) :
    nrd (r.compose t).a (r.compose t).w = nrd r.a r.w * nrd t.a t.w := by
  rw [← Spin.pack_norm,Turn.compose,Turn.formula_mul,map_mul,Spin.pack_norm,Spin.pack_norm]

def localGroup (p : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (V ℚ_[p])) where
  carrier := {x | ∃ r : Turn p, x = r.act}
  one_mem' := ⟨_,Turn.identity_act.symm⟩
  mul_mem' := by
    rintro _ _ ⟨r,rfl⟩ ⟨t,rfl⟩
    exact ⟨_,(r.act_compose t).symm⟩
  inv_mem' := by
    rintro _ ⟨r,rfl⟩
    exact ⟨_,(conjugate_act r).symm⟩

def integralGroup (p : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (V ℚ_[p])) where
  carrier := {x | ∃ r : Turn p, x = r.act ∧ IsUnit (nrd r.a r.w)}
  one_mem' := ⟨_,Turn.identity_act.symm,by simp [Turn.identity,nrd,sqn]⟩
  mul_mem' := by
    rintro _ _ ⟨r,rfl,h⟩ ⟨t,rfl,k⟩
    exact ⟨_,(r.act_compose t).symm,by rw [product_norm];exact h.mul k⟩
  inv_mem' := by
    rintro _ ⟨r,rfl,h⟩
    exact ⟨_,(conjugate_act r).symm,by simpa [conjugate,opposite]⟩

def restrictedProduct : Subgroup Action where
  carrier := {x | (∀ p, ∀ [Fact (Nat.Prime p)], x.run p ∈ localGroup p) ∧
    ∃ k : ℕ, ∀ p, ∀ [Fact (Nat.Prime p)], k < p → x.run p ∈ integralGroup p}
  one_mem' := ⟨fun _ _ => (localGroup _).one_mem,0,fun _ _ _ => (integralGroup _).one_mem⟩
  mul_mem' := by
    rintro x y ⟨r,k,h⟩ ⟨t,l,b⟩
    exact ⟨fun p _ => (localGroup p).mul_mem (r p) (t p),max k l,
      fun p _ e => (integralGroup _).mul_mem (h p (by omega)) (b p (by omega))⟩
  inv_mem' := by
    rintro x ⟨r,k,h⟩
    exact ⟨fun p _ => (localGroup p).inv_mem (r p),k,
      fun p _ e => (integralGroup _).inv_mem (h p e)⟩

abbrev Ad := ↥restrictedProduct

def fromTuple (x : Action) (h : x.Restricted) : Ad := by
  refine ⟨x,h.1,?_⟩
  obtain ⟨k,g⟩ := h.2
  exact ⟨k,fun p _ e => by rw [g p e];exact (integralGroup _).one_mem⟩

def evalAt (p : ℕ) [Fact p.Prime] : Ad →* Equiv.Perm (V ℚ_[p]) where
  toFun x := x.val.run p
  map_one' := rfl
  map_mul' _ _ := rfl

theorem acts (x : Ad) (p : ℕ) [Fact p.Prime] : ∃ r : Turn p, evalAt p x = r.act :=
  x.property.1 p

def U (C : Catalogue m) : Subgroup Ad :=
  ⨅ (p : ℕ) (_inst : Fact p.Prime), (C.U p).comap (evalAt p)

def K : Subgroup Ad :=
  ⨅ (p : ℕ) (_inst : Fact p.Prime) (_ : p%2=1), (integralGroup p).comap (evalAt p)

theorem inU {C : Catalogue m} {x : Ad} : x ∈ U C ↔
    ∀ p : ℕ, ∀ [Fact p.Prime], evalAt p x ∈ C.U p := by
  simp only [U,Subgroup.mem_iInf,Subgroup.mem_comap]

theorem inK {x : Ad} : x ∈ K ↔
    ∀ p : ℕ, ∀ [Fact p.Prime], p%2=1 → evalAt p x ∈ integralGroup p := by
  simp only [K,Subgroup.mem_iInf,Subgroup.mem_comap]

end Pollock.Canonical
