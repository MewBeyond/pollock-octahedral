module

public import Pollock.Companion.Regular

/-! A fixed list of 95 forms from Jones and Pall, Table I, page 190.
    Regularity is an input here and is proved in Pollock.Switch.Verified. -/
@[expose] public section
namespace Pollock.Companion

def forms : List Triple := [
  ⟨1,1,1⟩,⟨1,1,2⟩,⟨1,1,3⟩,⟨1,1,4⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,1,8⟩,
  ⟨1,1,9⟩,⟨1,1,12⟩,⟨1,1,16⟩,⟨1,1,24⟩,⟨1,2,2⟩,⟨1,2,3⟩,⟨1,2,4⟩,
  ⟨1,2,5⟩,⟨1,2,6⟩,⟨1,2,8⟩,⟨1,2,10⟩,⟨1,2,16⟩,⟨1,2,32⟩,⟨1,3,3⟩,
  ⟨1,3,4⟩,⟨1,3,6⟩,⟨1,3,9⟩,⟨1,3,10⟩,⟨1,3,12⟩,⟨1,3,18⟩,⟨1,3,30⟩,
  ⟨1,3,36⟩,⟨1,4,4⟩,⟨1,4,6⟩,⟨1,4,8⟩,⟨1,4,12⟩,⟨1,4,16⟩,⟨1,4,24⟩,
  ⟨1,4,36⟩,⟨1,5,5⟩,⟨1,5,8⟩,⟨1,5,10⟩,⟨1,5,25⟩,⟨1,5,40⟩,⟨1,6,6⟩,
  ⟨1,6,9⟩,⟨1,6,16⟩,⟨1,6,18⟩,⟨1,6,24⟩,⟨1,8,8⟩,⟨1,8,16⟩,⟨1,8,24⟩,
  ⟨1,8,32⟩,⟨1,8,40⟩,⟨1,8,64⟩,⟨1,9,9⟩,⟨1,9,12⟩,⟨1,9,24⟩,⟨1,10,30⟩,
  ⟨1,12,12⟩,⟨1,16,16⟩,⟨1,16,24⟩,⟨1,16,48⟩,⟨1,24,24⟩,⟨1,24,72⟩,⟨1,40,120⟩,
  ⟨1,48,144⟩,⟨2,2,3⟩,⟨2,3,3⟩,⟨2,3,6⟩,⟨2,3,8⟩,⟨2,3,9⟩,⟨2,3,12⟩,
  ⟨2,3,18⟩,⟨2,3,48⟩,⟨2,5,6⟩,⟨2,5,10⟩,⟨2,5,15⟩,⟨2,6,9⟩,⟨2,6,15⟩,
  ⟨3,3,4⟩,⟨3,3,8⟩,⟨3,4,4⟩,⟨3,4,12⟩,⟨3,4,36⟩,⟨3,8,8⟩,⟨3,8,12⟩,
  ⟨3,8,24⟩,⟨3,8,48⟩,⟨3,8,72⟩,⟨3,10,30⟩,⟨3,16,48⟩,⟨3,40,120⟩,⟨5,6,15⟩,
  ⟨5,8,24⟩,⟨5,8,40⟩,⟨8,9,24⟩,⟨8,15,24⟩]

theorem form_count : forms.length = 95 ∧ forms.Nodup := by decide +kernel

theorem supported : ∀ g ∈ forms, Supported g := by
  unfold Supported
  decide +kernel

def JonesPall : Prop := ∀ g ∈ forms, Regular g

def Reordered (f k : Triple) : Prop :=
  f = k ∨ f = ⟨k.a,k.c,k.b⟩ ∨ f = ⟨k.b,k.a,k.c⟩ ∨
  f = ⟨k.b,k.c,k.a⟩ ∨ f = ⟨k.c,k.a,k.b⟩ ∨ f = ⟨k.c,k.b,k.a⟩

def Compatible (f g : Triple) (h : ℕ) : Prop :=
  ∃ k : Triple, Reordered f k ∧
    ∃ a b c : ℕ, k.a*a^2 = h*g.a ∧ k.b*b^2 = h*g.b ∧ k.c*c^2 = h*g.c

variable {f g k : Triple} {n h p m : ℕ}

theorem permute (r : Reordered f k) (v : Represents k 1 n ℕ) : Represents f 1 n ℕ := by
  obtain ⟨x,y,z,e⟩ := v
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨x,y,z,e⟩
  · exact ⟨x,z,y,by simp [Triple.F] at e ⊢; omega⟩
  · exact ⟨y,x,z,by simp [Triple.F] at e ⊢; omega⟩
  · exact ⟨y,z,x,by simp [Triple.F] at e ⊢; omega⟩
  · exact ⟨z,x,y,by simp [Triple.F] at e ⊢; omega⟩
  · exact ⟨z,y,x,by simp [Triple.F] at e ⊢; omega⟩

theorem substitute (v : Represents g h n ℕ) (w : Compatible f g h) : Represents f 1 n ℕ := by
  obtain ⟨k,r,a,b,c,ha,hb,hc⟩ := w
  obtain ⟨x,y,z,e⟩ := v
  apply permute r
  refine ⟨a*x,b*y,c*z,?_⟩
  simp only [Triple.F,Nat.cast_id,one_mul,mul_pow,← mul_assoc,ha,hb,hc] at e ⊢
  linear_combination e

def Check (g : Triple) (h n p m : ℕ) : Prop :=
  let D := p^(m+1+eps p)
  ∀ r : Fin D, r.val ≡ n [MOD p^m] →
    ∃ x y z : Fin D, r.val ≡ h * g.F x.val y.val z.val [MOD D]

theorem Check.test (hp : 0 < p) (c : Check g h n p m) : Test g h n p m := by
  intro r hr
  let D := p^(m+1+eps p)
  have pos : 0 < D := by unfold D;positivity
  have a : r%D ≡ r [MOD D] := Nat.mod_modEq r D
  obtain ⟨x,y,z,u⟩ := c ⟨r%D,Nat.mod_lt r pos⟩
    ((a.of_dvd (Nat.pow_dvd_pow p (by omega : m ≤ m+1+eps p))).trans hr)
  exact ⟨x.val,y.val,z.val,a.symm.trans u⟩

def Family (pool : List Triple) : Prop := ∀ g ∈ pool, Supported g ∧ Regular g

theorem JonesPall.family (jp : JonesPall) : Family forms :=
  fun g hg => ⟨supported g hg,jp g hg⟩

/-- A single witness must pass all three tests simultaneously. -/
def Passes (pool : List Triple) (f : Triple) (n : ℕ) : Prop :=
  ∃ g ∈ pool, ∃ h : ℕ, h ∣ 62208 ∧ Compatible f g h ∧
    Check g h n 2 8 ∧ Check g h n 3 5 ∧ Check g h n 5 1

variable {pool : List Triple}

theorem Passes.represents (jp : Family pool) (w : Passes pool f n) : Represents f 1 n ℕ := by
  by_cases e : n = 0
  · exact ⟨0,0,0,by simp [Triple.F,e]⟩
  obtain ⟨g,hg,h,hh,co,t2,t3,t5⟩ := w
  apply substitute _ co
  exact test_regular (jp g hg).1 hh (Nat.pos_of_ne_zero e) (jp g hg).2
    (t2.test (by decide)) (t3.test (by decide)) (t5.test (by decide))

end Pollock.Companion
