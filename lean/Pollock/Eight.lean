module

public import Pollock.Box
public import Pollock.Finite
public import Pollock.Gram.Squares

/-! The unconditional eight-term theorem. -/
@[expose] public section
namespace Pollock

theorem oddFirst {x y z k : ℕ} (h : x^2+y^2+z^2 = 8*k+3) : x%2 = 1 := by
  have chk : ∀ a b c : Fin 8, (a.val^2+b.val^2+c.val^2)%8 = 3 → a.val%2 = 1 := by
    decide +kernel
  have ht := ((Nat.mod_modEq x 8).pow 2).add ((Nat.mod_modEq y 8).pow 2)
  have hs := ht.add ((Nat.mod_modEq z 8).pow 2)
  rw [h] at hs
  have hh := chk ⟨x%8,by omega⟩ ⟨y%8,by omega⟩ ⟨z%8,by omega⟩
    (hs.trans (by simp [Nat.ModEq] : 8*k+3 ≡ 3 [MOD 8]))
  change x%8%2 = 1 at hh
  omega

theorem tri_square (x : ℕ) : (2*x+1)^2 = 8*tri x + 1 := by
  linarith [doubleTri x]

theorem gauss (k : ℕ) : ∃ x y z, tri x + tri y + tri z = k := by
  have h : ¬∃ a b : ℕ, 8*k+3 = 4^a*(8*b+7) := by
    rintro ⟨a,b,e⟩
    cases a with
    | zero => simp at e; omega
    | succ a => rw [pow_succ, mul_right_comm] at e; omega
  obtain ⟨x,y,z,e⟩ := (Gram.three_squares _).mpr h
  have hx := oddFirst e
  have hy := oddFirst (x := y) (y := x) (z := z) (k := k) (by omega)
  have hz := oddFirst (x := z) (y := y) (z := x) (k := k) (by omega)
  obtain ⟨u,hu⟩ : ∃ u, x = 2*u+1 := ⟨x/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, y = 2*v+1 := ⟨y/2,by omega⟩
  obtain ⟨w,hw⟩ : ∃ w, z = 2*w+1 := ⟨z/2,by omega⟩
  rw [hu,hv,hw,tri_square,tri_square,tri_square] at e
  exact ⟨u,v,w,by omega⟩

def asym (r x : ℕ) := oct (r+1+x)+oct (r-x)

theorem onePair {p r x : ℕ} (hp : p = 2*r+1) (hx : x ≤ r) :
    6*asym r x = p*(p^2+5)+24*p*tri x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hx
  unfold asym
  rw [Nat.add_sub_cancel_left, hp, show 6 = 2*3 by rfl, mul_assoc 2 3,
    Nat.mul_add 3, triple, triple, show 24 = 12*2 by rfl,
    show 12*2*(2*(x+d)+1)*tri x = 12*(2*(x+d)+1)*(2*tri x) by ring, doubleTri]
  unfold raw
  ring

theorem asymmetric {p r x y z : ℕ} (hp : p = 2*r+1) (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ r) :
    asym r x + asym r y + asym r z = base p + 4*p*(tri x+tri y+tri z) := by
  have hd := doubleBase (show p%2 = 1 by omega)
  linarith only [hd, onePair hp hx, onePair hp hy, onePair hp hz]

theorem tri_bound {p r x k : ℕ} (hp : p = 2*r+1) (hx : tri x ≤ k)
    (h : base p+4*p*k ≤ p^3+2*p) : x ≤ r := by
  have hd := doubleBase (show p%2 = 1 by omega)
  have e : p*(8*k+1) ≤ p*p^2 := by linarith only [hd,h]
  have hs := Nat.le_of_mul_le_mul_left e (by omega : 0 < p)
  have hl : (2*x+1)^2 ≤ p^2 := by rw [tri_square]; omega
  by_contra! he
  have ha : p < 2*x+1 := by omega
  nlinarith

theorem pairReduction {n p u v : ℕ} (ho : p%2 = 1)
    (hle : base p+(oct u+oct v) ≤ n)
    (hm : base p+(oct u+oct v) ≡ n [MOD 4*p])
    (hmax : n ≤ p^3+2*p+(oct u+oct v)) : Rep 8 n := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  obtain ⟨r,hp⟩ : ∃ r, p = 2*r+1 := ⟨p/2,by omega⟩
  obtain ⟨x,y,z,g⟩ := gauss k
  have h : base p+4*p*k ≤ p^3+2*p := by omega
  have a := asymmetric (x := x) (y := y) (z := z) hp (tri_bound hp (by omega) h)
    (tri_bound hp (by omega) h) (tri_bound hp (by omega) h)
  rw [g] at a
  unfold asym at a
  have result := ((((((((show Rep 0 0 from rfl).add v).add u).add (r-z)).add (r+1+z)).add
    (r-y)).add (r+1+y)).add (r-x)).add (r+1+x)
  convert result using 1
  omega

theorem eight (n : ℕ) : Rep 8 n := by
  by_cases hs : n ≤ 10000000000000
  · exact finite_eight n (Nat.zero_le _) hs
  obtain ⟨p,u,v,_,_,ho,hle,hm,ht⟩ := box n (by omega)
  exact pairReduction ho hle hm (by omega)

theorem theorem1 (n : ℕ) (_hn : 1 ≤ n) :
    ∃ f : Fin 8 → ℕ, n = ∑ i, oct (f i) := (rep_iff 8 n).mp (eight n)

end Pollock
