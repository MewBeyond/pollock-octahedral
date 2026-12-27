module

public import Pollock.Projective.Stairs

/-! The Minkowski sum stays inside the cubic budget. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset PrimeBox

def budget (p : ℕ) (r : ℕ × ℕ) := 10*(r.1^3+r.2^3) ≤ 7*p^3

variable {p : ℕ}

theorem expand_budget {a : ℕ × ℕ} (h : a ∈ stairs p) (l : ℕ) :
    budget p (shift l+a+a) ∧ (a.1+a.2)%4=3 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨_,hx,hy,he⟩ := strip_bounds hi
  refine ⟨?_,he⟩
  have hx' : 1000*(1+a.1+a.1) ≤ 44*(i.val+1)*p := by
    have hv : 2000*step p ≤ 11*p := by unfold step;omega
    have hv' := Nat.mul_le_mul_left (i.val+1) hv
    linarith only [hx,hv']
  have hy' : 1000*(1+l%4+a.2+a.2) ≤ height i*p := by unfold rows at hy;omega
  have u := Nat.pow_le_pow_left hx' 3
  have v := Nat.pow_le_pow_left hy' 3
  have w := Nat.mul_le_mul_right (p^3) (ceiling i)
  rw [mul_pow,mul_pow] at u v
  simp only [budget,shift,Prod.fst_add,Prod.snd_add]
  linarith only [u,v,w]

theorem jensen (x y : ℕ) : (x+y)^3 ≤ 4*(x^3+y^3) := by
  wlog h : x ≤ y generalizing x y
  · simpa only [add_comm y x,add_comm (y^3) (x^3)] using this y x (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  linarith only [Nat.zero_le (d^3),Nat.zero_le (x*d^2)]

theorem midpoint (v x y : ℕ) : 2*(v+x+y)^3 ≤ (v+x+x)^3+(v+y+y)^3 := by
  linarith only [jensen (v+x+x) (v+y+y)]

theorem stay {a b : ℕ × ℕ} (ha : a ∈ stairs p) (hb : b ∈ stairs p) (l : ℕ) :
    budget p (shift l+a+b) := by
  have x := (expand_budget ha l).1
  have y := (expand_budget hb l).1
  simp only [budget,Prod.fst_add,Prod.snd_add] at *
  linarith only [x,y,midpoint (shift l).1 a.1 b.1,midpoint (shift l).2 a.2 b.2]

theorem tiny {r : ℕ × ℕ} (hp : 0 < p) (h : budget p r) : small p r := by
  have u : 0 < p^3 := by positivity
  unfold budget at h
  constructor
  · by_contra! e
    have := Nat.pow_le_pow_left e 3
    omega
  by_contra! e
  have := Nat.pow_le_pow_left e 3
  omega

theorem stairs_main [Fact p.Prime] (hw : Hasse) (hp : 21500 ≤ p) (l : ℕ) :
    6*Real.sqrt p*(p:ℝ)^2 < (fibre p l).card*((stairs p).card:ℝ) := by
  have s : 146 ≤ Real.sqrt p := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith only [show (21500:ℝ) ≤ p by exact_mod_cast hp]
  have k := mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg p)
  have r := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have h : 0.986*(p:ℝ) ≤ (fibre p l).card := by
    linarith only [s,k,r,(abs_le.mp (affine hw p (by omega) l)).1]
  apply lt_of_lt_of_le _ (mul_le_mul h (area hp) (by positivity) (by positivity))
  have g : 6*Real.sqrt p < 0.986*0.042*p := by linarith only [s,k,r]
  have p' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  linarith only [mul_lt_mul_of_pos_right g (sq_pos_of_pos p')]

theorem cubic_find [Fact p.Prime] (hw : Hasse) (bw : Bombieri) (hp : 21500 ≤ p) (l : ℕ) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 10*(u^3+v^3) ≤ 7*p^3 ∧
      u+v ≡ l [MOD 4] ∧ OnCurve p l u v := by
  classical
  have sm (a : ℕ × ℕ) (ha : a ∈ stairs p) : small p a := by
    have e := tiny (by omega) (stay ha ha l)
    simp only [small,Prod.fst_add,Prod.snd_add] at *
    omega
  obtain ⟨a,ha,b,hb,ht⟩ := collision l (shift l) (stairs p) bw (by omega)
    sm (fun _ h _ k => tiny (by omega) (stay h k l)) (stairs_main hw hp l)
  refine ⟨(shift l+a+b).1,(shift l+a+b).2,?_,?_,stay ha hb l,?_,(mem_filter.mp ht).2⟩
  all_goals
    have x := (expand_budget ha l).2
    have y := (expand_budget hb l).2
    simp only [shift,Prod.fst_add,Prod.snd_add,Nat.ModEq]
    omega

end Pollock.Projective
