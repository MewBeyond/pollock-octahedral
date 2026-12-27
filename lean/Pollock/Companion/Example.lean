module

public import Pollock.Companion.Masks
public import Pollock.Gram.Squares

/-! A complete individual certificate at 2^100+2. It includes the full
    lifts of each local profile. No regularity premise is used here. -/
@[expose] public section
namespace Pollock.Companion.Example

def ones : Triple := ⟨1,1,1⟩

theorem by_three {n D a : ℕ} (hn : n%4 = 1 ∨ n%4 = 2) (h : n ≡ a [MOD D]) (hd : 0 < D) :
    ∃ x y z : Fin D, a ≡ 1*ones.F x.val y.val z.val [MOD D] := by
  have v : ¬∃ i j : ℕ, n = 4^i*(8*j+7) := by
    rintro ⟨i,j,e⟩
    cases i with
    | zero => simp at e; omega
    | succ i => rw [pow_succ,mul_right_comm] at e; omega
  obtain ⟨x,y,z,e⟩ := (Gram.three_squares _).mpr v
  refine ⟨⟨x%D,Nat.mod_lt _ hd⟩,⟨y%D,Nat.mod_lt _ hd⟩,⟨z%D,Nat.mod_lt _ hd⟩,h.symm.trans ?_⟩
  rw [← e,one_mul]
  simpa only [Triple.F,ones,Nat.cast_id,one_mul] using
    ones.congr (Nat.mod_modEq x D).symm (Nat.mod_modEq y D).symm (Nat.mod_modEq z D).symm

theorem odd_profile {s p m k : ℕ} (h : (p^(m+1+eps p)).Coprime 4)
    (hp : 0 < p) : Profile ones 1 s p m k := by
  intro r _
  obtain ⟨j,a,b⟩ := Nat.chineseRemainder h r.val 1
  exact by_three (Or.inl b) a (pow_pos hp _)

theorem common : Common forms ones 4 0 10 0 0 := by
  refine ⟨ones,by simp [forms,ones],1,one_dvd _,?_,?_,
    odd_profile (by decide) (by decide),odd_profile (by decide) (by decide)⟩
  · exact ⟨ones,Or.inl rfl,1,1,1,rfl,rfl,rfl⟩
  · intro r hr
    apply by_three (n:=r.val) _ (Nat.ModEq.refl _) (by decide)
    right
    change r.val%16 = 10%16 at hr
    omega

def trial : Trial := ⟨ones,8,536870912,9,30,4,0,10,0,0⟩
def five : Five := ⟨4,3,1,Or.inl rfl⟩
def y : ℕ := 12388829474
def z : ℕ := 11975160243
def X : ℕ := 24363989718
def e : ℕ := 243717139623382042087
def M : ℕ := 22817735359840093210
def t : ℕ := 4831838208
def u : ℕ := 8257862358
def N : ℕ := 2^100+2

theorem hit : Hit forms trial y z 1 345 five 24 10 11 3 3 3 := by
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,?_,?_,common⟩
  · constructor <;> decide +kernel
  · exact ⟨2,15,by decide +kernel⟩
  · unfold Five.test
    decide +kernel

theorem arithmetic :
    2*y^3 ≤ 3*N ∧ 3*N < 2*(y+1)^3 ∧ y+z+1 = X ∧
    oct X = N+8*R*e ∧ (6*X^2+1)%512 = 345 ∧ X = u+30*536870912 ∧
    t = 9*536870912 ∧ N = oct u + 6*oct t + 4*t*M ∧ M < t^2 ∧
    M = 4776791319^2+201132^2+118795^2 := by decide +kernel

def at27 (j : ℕ) : Prop :=
    (6*X^2+1)*j+2*R^2*j^3 ≡ 24*e+6*X*R*j^2 [MOD 27]

theorem roots : at27 24 ∧ at27 10 ∧ at27 11 ∧
    30 ≡ 8*24+2*3*9 [MOD 27] ∧ X%5 = 3 ∧ (8*e+4)%5 = 0 ∧ R%5 = 1 ∧
    M%5 = 0 ∧ M%16 = 10 := by
  unfold at27
  decide +kernel

theorem indices : 2^100+2 =
    oct 9608629527 + oct 55046889 + oct 4832039340 + oct 4831637076 +
    oct 4831957003 + oct 4831719413 + oct 8257862358 := by decide +kernel

end Pollock.Companion.Example
