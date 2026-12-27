module

public import Pollock.Lift

/-! A box of side proportional to the modulus. No prime distribution result is used. -/
@[expose] public section
namespace Pollock

theorem moveSlope {D x y : ℕ} (hd : 27 ∣ D) (ho : D%2 = 1)
    (hr : y^2 ≡ 205*x^2+34 [MOD 27]) (t : ℕ) :
    ∃ i j : ℕ, slope x D i + slope y D j ≡ t [MOD 324] ∧
      (i+1)^3+(j+1)^3 ≤ 9331 ∧ i ≤ 20 ∧ j ≤ 20 := by
  obtain ⟨i,j,h,g,l,r⟩ := moves (unitSlope x ^ 53*t)
  refine ⟨i,j,?_,g,l,r⟩
  have w := (slope_mod hd ho x i).add
    ((slope_mod hd ho y j).trans ((unitSlope_ratio hr).mul_right j))
  rw [show unitSlope x*i + 205*unitSlope x*j = unitSlope x*(i+205*j) by ring] at w
  refine (w.trans (h.mul_left _)).trans ?_
  rw [show unitSlope x*(unitSlope x^53*t) = unitSlope x^54*t by ring]
  simpa only [one_mul] using (unitSlope_unit x).mul_right t

/-- Use D itself for the zero residue. The box inequality is non-strict. -/
theorem positiveResidue {D x : ℕ} (hd : 0 < D) (hx : x < D) :
    ∃ y, 0 < y ∧ y ≤ D ∧ y ≡ x [MOD D] := by
  by_cases h : x = 0
  · exact ⟨D,hd,le_rfl,by simp [Nat.ModEq,h]⟩
  · exact ⟨x,by omega,hx.le,Nat.ModEq.refl _⟩

theorem shortPair {b c : ℕ} (hb : 3 ≤ b) (hc : c ≤ 93) (ho : c%2 = 1) (n : ℕ) :
    let D := 3^b*c
    ∃ u v, 0 < u ∧ 0 < v ∧ oct u+oct v ≡ n [MOD 4*(27*D)] ∧
      3*(oct u+oct v) ≤ 18662*D^3+42*D := by
  let D := 3^b*c
  have hd : 0 < D := Nat.mul_pos (by positivity) (by omega)
  have dh : 27 ∣ D := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hb) _
  have do' : D%2 = 1 := by
    have hp := (show 3 ≡ 1 [MOD 2] by decide).pow b
    simpa [D,Nat.ModEq, Nat.mul_mod, ho] using hp.mul_right c
  obtain ⟨x₀,y₀,hx₀,hy₀,h₀,g₀⟩ := initialPair hb hc ho n
  obtain ⟨x,px,hx,ex⟩ := positiveResidue hd hx₀
  obtain ⟨y,py,hy,ey⟩ := positiveResidue hd hy₀
  have h := ((raw_congr ex).add (raw_congr ey)).trans h₀
  have g := (((ey.of_dvd dh).pow 2).trans g₀).trans
    ((((ex.of_dvd dh).pow 2).mul_left 205).add_right 34).symm
  obtain ⟨t,ht⟩ := carry hd h 324 (by decide)
  obtain ⟨i,j,hm,hi,hl,hr⟩ := moveSlope dh do' g t
  refine ⟨x+D*i,y+D*j,by omega,by omega,?_,?_⟩
  · apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    rw [mul_add, triple, triple, expandRaw, expandRaw,
      show 3*(4*(27*D)) = D*324 by ring,
      show (raw x+D*slope x D i)+(raw y+D*slope y D j) =
          (raw x+raw y) + D*(slope x D i+slope y D j) by ring]
    exact ((hm.mul_left' D).add_left _).trans ht
  · have bx : x + D*i ≤ (i+1)*D := by rw [add_mul,one_mul,mul_comm i]; omega
    have by' : y + D*j ≤ (j+1)*D := by rw [add_mul,one_mul,mul_comm j]; omega
    have hcub := Nat.add_le_add (Nat.pow_le_pow_left bx 3) (Nat.pow_le_pow_left by' 3)
    rw [mul_pow (i+1) D, mul_pow (j+1) D, ← add_mul] at hcub
    have h3 := hcub.trans (Nat.mul_le_mul_right (D^3) hi)
    have h1 := bx.trans (Nat.mul_le_mul_right D (show i+1 ≤ 21 by omega))
    have h2 := by'.trans (Nat.mul_le_mul_right D (show j+1 ≤ 21 by omega))
    rw [mul_add, triple, triple]
    unfold raw
    change _ ≤ 18662*D^3+42*D
    omega

/-- Scales between consecutive powers of three. -/
def Scale (p : ℕ) : Prop := ∃ b c : ℕ, 3 ≤ b ∧ 31 ≤ c ∧ c ≤ 93 ∧
    c%2 = 1 ∧ p = 27*(3^b*c)

theorem scale0 : Scale 22599 :=
  ⟨3,31,by decide,by decide,by decide,by decide,rfl⟩

theorem scale_step {p : ℕ} (h : Scale p) :
    ∃ q, Scale q ∧ p < q ∧ 31*q ≤ 33*p := by
  obtain ⟨b,c,hb,lo,hi,ho,rfl⟩ := h
  have pos : 0 < 3^b := by positivity
  by_cases hc : c ≤ 91
  · refine ⟨27*(3^b*(c+2)), ⟨b,c+2,hb,by omega,by omega,by omega,rfl⟩, ?_, ?_⟩
    · rw [mul_add]; omega
    · have := Nat.mul_le_mul_left (3^b) lo
      rw [mul_add]
      omega
  · have e : c = 93 := by omega
    subst c
    refine ⟨27*(3^(b+1)*33), ⟨b+1,33,by omega,by decide,by decide,by decide,rfl⟩, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega

theorem scale_exists (n : ℕ) (hn : 10000000000000 ≤ n) :
    ∃ p, Scale p ∧ 22599 ≤ p ∧ 41*p^3 ≤ 50*n ∧ n ≤ p^3 := by
  classical
  let P : ℕ → Prop := fun p => Scale p ∧ 22599 ≤ p ∧ 41*p^3 ≤ 50*n
  let p := Nat.findGreatest P (50*n)
  have h : P p := Nat.findGreatest_spec (by omega : 22599 ≤ 50*n)
    (show P 22599 from ⟨scale0, le_rfl, by norm_num; omega⟩)
  refine ⟨p,h.1,h.2.1,h.2.2,?_⟩
  by_contra! hl
  obtain ⟨q,hq,hpq,hqq⟩ := scale_step h.1
  have e := Nat.pow_le_pow_left hqq 3
  rw [mul_pow, mul_pow] at e
  have eq : 41*q^3 ≤ 50*n := by norm_num at e; omega
  have qp : q ≤ q^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 1 ≤ 3)
  exact Nat.findGreatest_is_greatest (P := P) (n := 50*n) hpq (by omega)
    ⟨hq,by have := h.2.1; omega,eq⟩

def base (p : ℕ) := p*(p^2+5)/2

theorem scale_odd {p : ℕ} (h : Scale p) : p%2 = 1 := by
  obtain ⟨b,c,_,_,_,ho,rfl⟩ := h
  have e := ((show 3 ≡ 1 [MOD 2] by decide).pow b).mul_right c
  simpa [Nat.ModEq,Nat.mul_mod,ho] using e.mul_left 27

theorem doubleBase {p : ℕ} (hp : p%2 = 1) : 2*base p = p*(p^2+5) := by
  obtain ⟨r,hr⟩ : ∃ r, p = 2*r+1 := ⟨p/2,by omega⟩
  apply Nat.mul_div_cancel'
  rw [hr]
  exact ⟨(2*r+1)*(2*r^2+2*r+3),by ring⟩

theorem box (n : ℕ) (hn : 10000000000000 ≤ n) :
    ∃ p u v, 0 < u ∧ 0 < v ∧ p%2 = 1 ∧ base p + (oct u + oct v) ≤ n ∧
      base p + (oct u + oct v) ≡ n [MOD 4*p] ∧ n ≤ p^3 := by
  obtain ⟨p,h,hp,lo,hi⟩ := scale_exists n hn
  have odd := scale_odd h
  have hb := doubleBase odd
  obtain ⟨b,c,hb',_,hc,ho,rfl⟩ := h
  let D := 3^b*c
  obtain ⟨u,v,pu,pv,hu,hv⟩ := shortPair hb' hc ho (n - base (27*D))
  change 22599 ≤ 27*D at hp
  change 41*(27*D)^3 ≤ 50*n at lo
  change 2*base (27*D) = 27*D*((27*D)^2+5) at hb
  change 3*(oct u+oct v) ≤ 18662*D^3+42*D at hv
  have h3 : 100*D ≤ D^3 := by
    have e := Nat.pow_le_pow_left (show 10 ≤ D by omega) 2
    rw [pow_succ]
    exact Nat.mul_le_mul_right D e
  have le : base (27*D)+(oct u+oct v) ≤ n := by
    linarith only [h3,hb,hv,lo]
  refine ⟨27*D,u,v,pu,pv,odd,le,?_,hi⟩
  have e := hu.add_left (base (27*D))
  rw [Nat.add_sub_of_le (by omega : base (27*D) ≤ n)] at e
  exact e

end Pollock
