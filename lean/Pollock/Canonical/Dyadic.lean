module

public import Pollock.Canonical.Switch

/-! The dyadic image of a local rotation and of its rational subgroup.
    All three marked directions arise from actual quaternion rotations. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Pollock.Lattice

def induces (u : Rot 2) (f : Dyadic.rotations) :=
  ∀ x : Dyadic.W, u (raiseV x) = raiseV (f.val x)

theorem induces_unique {u : Rot 2} {f g} (a : induces u f) (b : induces u g) : f = g :=
  Subtype.ext (Equiv.ext fun x => raise_inj ((a x).symm.trans (b x)))

theorem induces_mul {u t : Rot 2} {f g} (a : induces u f) (b : induces t g) :
    induces (u*t) (f*g) := by
  intro x
  rw [Equiv.Perm.mul_apply,b,a]
  rfl

theorem induces_inv {u : Rot 2} {f} (a : induces u f) : induces u⁻¹ f⁻¹ := by
  intro x
  apply u.injective
  rw [a]
  change u (u.symm _) = raiseV (f.val (f.val.symm _))
  simp

theorem dyadic_exists {u : Rot 2} (h : u ∈ localGroup 2) :
    ∃ f, induces u f := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨f,e⟩ := Dyadic.rotation_exists _ _ r.nz
  exact ⟨f,fun _ => r.apply (e _)⟩

theorem acts_two (x : Ad) : evalAt 2 x ∈ localGroup 2 := x.property.1 _

def two (x : Ad) := (dyadic_exists (acts_two x)).choose

theorem two_spec (x : Ad) : induces (evalAt 2 x) (two x) := (dyadic_exists (acts_two x)).choose_spec

theorem two_mul (x y : Ad) : two (x*y) = two x * two y := by
  apply induces_unique (two_spec _)
  rw [map_mul]
  exact induces_mul (two_spec _) (two_spec _)

def toTwo : Ad →* Dyadic.rotations where
  toFun := two
  map_one' := mul_right_cancel ((two_mul 1 1).symm.trans (by rw [mul_one,one_mul]))
  map_mul' := two_mul

def parity : Ad →* Equiv.Perm (Fin 3) := Dyadic.action.comp toTwo

theorem at_rational (g : Hurwitz.G) : parity (embed g) = Weights.act g := by
  obtain ⟨x,h,rfl⟩ := Hurwitz.integral g
  rw [Weights.perm_proj h]
  exact congrArg Dyadic.action (induces_unique (two_spec _) (dyad_projection h))

theorem marked_iff (r : Turn 2) :
    Mark r ↔ ∃ f, induces r.act f ∧ Dyadic.marked f := by
  constructor
  · rintro ⟨f,h,b⟩
    exact ⟨f,fun x => r.apply (b x),h⟩
  rintro ⟨f,k,h⟩
  obtain ⟨g,e⟩ := Dyadic.rotation_exists _ _ r.nz
  have eq : f = g := induces_unique k (fun x => r.apply (e x))
  exact ⟨f,h,by rwa [eq]⟩

def dyadic (m : ℕ) : Subgroup (Rot 2) where
  carrier := {u | u ∈ localGroup 2 ∧ ∃ f, induces u f ∧ (2 ∣ m → Dyadic.marked f)}
  one_mem' := ⟨(localGroup _).one_mem,1,fun _ => rfl,fun _ => by simp [Dyadic.marked]⟩
  mul_mem' := by
    rintro u v ⟨a,f,b,c⟩ ⟨d,g,e,h⟩
    refine ⟨(localGroup _).mul_mem a d,_,induces_mul b e,fun j => ?_⟩
    rw [Dyadic.marked,map_mul,Equiv.Perm.mul_apply,h j,c j]
  inv_mem' := by
    rintro u ⟨a,f,b,c⟩
    refine ⟨(localGroup _).inv_mem a,_,induces_inv b,fun j => ?_⟩
    rw [Dyadic.marked,map_inv]
    apply (Dyadic.action f).injective
    change Dyadic.action f ((Dyadic.action f).symm 0) = _
    rw [Equiv.apply_symm_apply,c j]

theorem dyadic_test (m : ℕ) (u : Rot 2) :
    u ∈ dyadic m ↔ ∃ r : Turn 2, u=r.act ∧ (2 ∣ m → Mark r) := by
  constructor
  · rintro ⟨⟨r,rfl⟩,f,h,k⟩
    exact ⟨r,rfl,fun t => (marked_iff _).mpr ⟨f,h,k t⟩⟩
  rintro ⟨r,rfl,h⟩
  have t : r.act ∈ localGroup 2 := ⟨r,rfl⟩
  obtain ⟨f,hf⟩ := dyadic_exists t
  refine ⟨t,f,hf,fun d => ?_⟩
  obtain ⟨g,hg,e⟩ := (marked_iff _).mp (h d)
  rwa [induces_unique hf hg]

theorem dyadic_iff (m : ℕ) (x : Ad) :
    evalAt 2 x ∈ dyadic m ↔ (2 ∣ m → parity x 0 = 0) := by
  constructor
  · rintro ⟨_,f,b,c⟩ h
    have t := c h
    rw [induces_unique b (two_spec x)] at t
    exact t
  exact fun h => ⟨acts_two x,_,two_spec x,h⟩

end Pollock.Canonical
