module

public import Pollock.Companion.Tree

/-! The 128 by 512 initial rectangles. A failed test may be replaced by
    the four smaller tests, including all derivative and five-adic states. -/
@[expose] public section
namespace Pollock.Companion

inductive Tile (pool : List Triple) (A : ℕ) (F : Five) : ℕ → ℕ → ℕ → Prop where
  | covered {Y Z side : ℕ} (t : Tree pool Y Z side A F 0 1 2 1 1 1) :
      Tile pool A F Y Z side
  | quarter {Y Z t : ℕ}
      (ll : Tile pool A F Y Z t) (lr : Tile pool A F Y (Z+t) t)
      (rl : Tile pool A F (Y+t) Z t) (rr : Tile pool A F (Y+t) (Z+t) t) :
      Tile pool A F Y Z (2*t)

def derivatives : Finset ℕ := (Finset.range 512).image fun x => (6*x^2+1)%512

def derivativeClasses : Finset ℕ := derivatives.image fun x => x%128

theorem binary_count : derivatives.card = 44 ∧ derivativeClasses.card = 12 := by
  decide +kernel

def Five.encode (b : Bool) (h l : ZMod 5) : Five :=
  if b then ⟨l,h,1,Or.inl rfl⟩ else ⟨l,h,4,Or.inr rfl⟩

theorem Five.complete (F : Five) : ∃ b h l, F = encode b h l := by
  obtain ⟨l,h,t,s⟩ := F
  rcases s with rfl|rfl
  · exact ⟨true,h,l,rfl⟩
  · exact ⟨false,h,l,rfl⟩

/-- The external finite input after reducing to explicit low-digit tests.
    Each coordinate in this quantifier has a finite range. -/
def BoardFor (pool : List Triple) : Prop :=
  ∀ (i : Fin 128) (j : Fin 512), ∀ A ∈ derivatives, ∀ b h l,
    Tile pool A (Five.encode b h l) (2*R+i.val*2^26) (j.val*2^26) (2^26)

variable {Y Z side A i j s X e : ℕ} {F : Five} {u : ℤ_[3]}

variable {pool : List Triple}

theorem Tile.sound (t : Tile pool A F Y Z side)
    (hi : Y ≤ i) (hi' : i < Y+side) (hj : Z ≤ j) (hj' : j < Z+side)
    (state : State A F s X e u) {x y z : ℤ_[3]}
    (roots : RootData (-8*e*u^2) (X*u) (u^2) x y z)
    (hx : Agree 1 x 0) (hy : Agree 1 y 1) (hz : Agree 1 z 2) :
    Found pool i j s X e := by
  induction t with
  | covered t =>
    apply t.sound hi hi' hj hj' state roots <;> simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
    · exact hx
    · exact hy
    · exact hz
  | @quarter Y Z t _ _ _ _ ll lr rl rr =>
    by_cases a : i < Y+t
    · by_cases b : j < Z+t
      · exact ll hi a hj b
      · exact lr hi a (by omega) (by omega)
    · by_cases b : j < Z+t
      · exact rl (by omega) (by omega) hj b
      · exact rr (by omega) (by omega) (by omega) (by omega)

theorem derivative_match (X : ℕ) :
    ∃ A ∈ derivatives, 6*X^2+1 ≡ A [MOD 512] := by
  have d : X%512 ∈ Finset.range 512 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  exact ⟨(6*(X%512)^2+1)%512,Finset.mem_image_of_mem _ d,classes X 8 8 le_rfl⟩

theorem locate {y z : ℕ} (lo : 2*R ≤ y) (hi : y < 4*R) (hz : z < 8*R) :
    ∃ (i : Fin 128) (j : Fin 512),
      2*R+i.val*2^26 ≤ y ∧ y < 2*R+i.val*2^26+2^26 ∧
      j.val*2^26 ≤ z ∧ z < j.val*2^26+2^26 := by
  unfold R at *
  refine ⟨⟨(y-2*2^32)/2^26,by omega⟩,⟨z/2^26,by omega⟩,?_⟩
  simp only
  omega

theorem BoardFor.search (B : BoardFor pool) : SearchFor pool := by
  intro y z lo hi hz s X e h
  obtain ⟨A,ha,hd⟩ := derivative_match X.val
  obtain ⟨F,hF⟩ := five_choice h X.val e.val
  obtain ⟨b,H,L,rfl⟩ := F.complete
  obtain ⟨u,a,c,d,hu,roots,hx,hy,hz'⟩ := three_choice h X.val e.val
  obtain ⟨i,j,r,w,t,v⟩ := locate lo hi hz
  exact (B i j A ha b H L).sound r w t v ⟨hu,hd,hF⟩ roots hx hy hz'

end Pollock.Companion
