module

public import Pollock.Torus.Group

/-! A concrete permutation action on the three isotropic lines modulo two. -/
@[expose] public section
noncomputable section
namespace Pollock.Dyadic
open Pollock.Lattice

def lift : Fin 3 → W := ![⟨1,1,0⟩,⟨0,1,1⟩,⟨1,0,1⟩]
def ray : Fin 3 → B := ![⟨1,1,0⟩,⟨0,1,1⟩,⟨1,0,1⟩]
def label (v : B) : Fin 3 := if v.z = 0 then 0 else if v.x = 0 then 1 else 2

theorem reduce_lift (i : Fin 3) : modp (lift i) = ray i := by
  fin_cases i <;> apply extV <;> simp [modp,lift,ray]

theorem weight (i : Fin 3) : sqn (ray i) = 0 ∧ (ray i ≠ modp zeroV) := by
  have g : ∀ j : Fin 3, sqn (ray j) = 0 ∧ ((ray j).x ≠ 0 ∨ (ray j).y ≠ 0) := by
    decide +kernel
  refine ⟨(g i).1,fun h => ?_⟩
  have t := (g i).2
  rw [h] at t
  simp [zeroV,modp] at t

theorem label_ray (i : Fin 3) : label (ray i) = i := by
  fin_cases i <;> rfl

theorem ray_label (x : B) (h : sqn x = 0) (ne : x ≠ modp zeroV) :
    ray (label x) = x := by
  have test : ∀ a b c : ZMod 2,
      a^2+b^2+c^2 = 0 → ¬(a = 0 ∧ b = 0 ∧ c = 0) →
      let t := ray (label ⟨a,b,c⟩)
      t.x = a ∧ t.y = b ∧ t.z = c := by decide +kernel
  have ns : ¬(x.x = 0 ∧ x.y = 0 ∧ x.z = 0) := by
    rintro ⟨a,b,c⟩
    apply ne
    apply extV <;> simp [a,b,c,modp,zeroV]
  obtain ⟨a,b,c⟩ := test x.x x.y x.z h ns
  exact extV a b c

theorem sqn_mod (v : W) : sqn (modp v) = PadicInt.toZMod (sqn v) := by
  simp only [modp,sqn,map_add,map_pow]

theorem fixes_zero (f : rotations) : f.val zeroV = zeroV := by
  have d (x : W) : diff x x = zeroV := by apply extV <;> simp [diff,zeroV]
  rw [← d zeroV,additive,d,d]

def image (f : rotations) (i : Fin 3) := label (modp (f.val (lift i)))

theorem model (f : rotations) (i : Fin 3) : ray (image f i) = modp (f.val (lift i)) := by
  apply ray_label
  · rw [sqn_mod,isometry,← sqn_mod,reduce_lift]
    exact (weight i).1
  intro e
  have u := (parity_iff f (lift i) zeroV).mp (by rwa [fixes_zero])
  rw [reduce_lift] at u
  exact (weight i).2 u

theorem injective (f : rotations) : Function.Injective (image f) := by
  intro i j e
  have t := congrArg ray e
  rw [model,model,parity_iff,reduce_lift,reduce_lift] at t
  exact Function.LeftInverse.injective label_ray t

def perm (f : rotations) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective f))

theorem acts (f : rotations) {x : W} {i : Fin 3} (e : modp x = ray i) :
    modp (f.val x) = ray (perm f i) := by
  change _ = ray (image f i)
  rw [model,parity_iff,reduce_lift,e]

def action : rotations →* Equiv.Perm (Fin 3) where
  toFun := perm
  map_one' := by
    apply Equiv.ext
    intro i
    change label (modp (lift i)) = i
    rw [reduce_lift,label_ray]
  map_mul' := by
    intro f g
    apply Equiv.ext
    intro i
    change label (modp (f.val (g.val (lift i)))) = perm f (perm g i)
    rw [acts f (acts g (reduce_lift i)),label_ray]

theorem unit_fixes (a : Z) (u : W) (f : rotations) (unit : IsUnit (nrd a u))
    (e : ∀ x, scale (nrd a u) (f.val x) = turn a u x) : action f = 1 := by
  have nz := (unit.map (PadicInt.toZMod : Z →+* ZMod 2)).ne_zero
  have one := (show ∀ c : ZMod 2, c ≠ 0 → c = 1 by decide +kernel) _ nz
  have t (x : W) : modp (turn a u x) = modp (scale (nrd a u) x) := by
    have add : ∀ a b : ZMod 2, a-b = a+b := by decide +kernel
    apply extV <;>
      simp only [modp,turn,nrd,scale,map_mul,map_sub,map_add,map_ofNat,map_pow,
        (show (2:ZMod 2) = 0 by decide),zero_mul,add_zero,add]
  have r (x : W) : modp (scale (nrd a u) x) = modp x := by
    apply extV <;> simp only [modp,scale,map_mul,one,one_mul]
  apply Equiv.ext
  intro i
  have w := t (lift i)
  rw [← e,r,r] at w
  change label (modp (f.val (lift i))) = i
  rw [w,reduce_lift,label_ray]

def cycle (x : W) : W := ⟨x.z,x.x,x.y⟩
def exchange (x : W) : W := ⟨x.y,x.x,-x.z⟩

theorem cycle_eq (x : W) :
    turn 1 ⟨1,1,1⟩ x = scale (nrd 1 ⟨1,1,1⟩) (cycle x) := by
  apply extV <;> simp only [cycle,turn,dot,nrd,sqn,scale] <;> ring

theorem exchange_eq (x : W) :
    turn 0 ⟨1,1,0⟩ x = scale (nrd 0 ⟨1,1,0⟩) (exchange x) := by
  apply extV <;> simp only [exchange,turn,dot,nrd,sqn,scale] <;> ring

theorem cycle_exists : ∃ f : rotations, ∀ i, action f i = i+1 := by
  have ne : nrd (1:Z) ⟨1,1,1⟩ ≠ 0 := by norm_num [nrd,sqn]
  obtain ⟨f,hf⟩ := rotation_exists _ _ ne
  refine ⟨f,fun i => ?_⟩
  have t := scale_inj ne ((hf (lift i)).trans (cycle_eq _))
  change label (modp (f.val (lift i))) = _
  rw [t]
  fin_cases i <;> simp [modp,cycle,lift] <;> rfl

theorem swap_exists : ∃ f : rotations, action f 0 = 0 ∧ action f 1 = 2 ∧ action f 2 = 1 := by
  have ne : nrd (0:Z) ⟨1,1,0⟩ ≠ 0 := by norm_num [nrd,sqn]
  obtain ⟨f,hf⟩ := rotation_exists _ _ ne
  have t (i : Fin 3) : action f i = -i := by
    change label (modp (f.val (lift i))) = _
    rw [scale_inj ne ((hf _).trans (exchange_eq _))]
    fin_cases i <;> simp [modp,exchange,lift] <;> rfl
  exact ⟨f,t 0,t 1,t 2⟩

theorem transitive (i : Fin 3) : ∃ f : rotations, action f 0 = i := by
  obtain ⟨f,hf⟩ := cycle_exists
  fin_cases i
  · exact ⟨1,by rw [map_one];rfl⟩
  · exact ⟨f,hf 0⟩
  · exact ⟨f*f,by rw [map_mul,Equiv.Perm.mul_apply,hf,hf]; rfl⟩

end Pollock.Dyadic
