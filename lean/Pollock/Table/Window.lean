module

public import Pollock.Table.Reduce

/-! Move the smallest term valuation to one of the last few levels. -/
@[expose] public section
namespace Pollock.Table
open Companion

variable {p n x y z a b c u v w r h : ℕ}

def shiftArg (p j x : ℕ) := p^j*x

theorem scaled_dvd (j : ℕ) (d : p^r ∣ a*x^2) :
    p^(r+2*j) ∣ a*(shiftArg p j x)^2 := by
  rw [shiftArg,mul_pow,mul_left_comm a,← pow_mul,mul_comm j, pow_add,mul_comm (p^r)]
  exact Nat.mul_dvd_mul_left _ d

theorem scaled_exact (j : ℕ) (pos : 0 < p) (d : Exact p r (a*x^2)) :
    Exact p (r+2*j) (a*(shiftArg p j x)^2) := by
  refine ⟨scaled_dvd j d.1,fun h => d.2 ?_⟩
  rw [shiftArg,mul_pow,mul_left_comm a,← pow_mul,mul_comm j,
    show r+2*j+1 = 2*j+(r+1) by omega,pow_add] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h

variable [Fact p.Prime]

theorem window (hn : n ≠ 0) (eq : a*x^2+b*y^2+c*z^2=n) :
    ∃ h ≤ orderAt p n, orderAt p n ≤ h+eps p+1 ∧
      ∃ i j k : ℕ, p^h ∣ a*i^2 ∧ p^h ∣ b*j^2 ∧ p^h ∣ c*k^2 ∧
        Ready p h n (a*i^2) (b*j^2) (c*k^2) := by
  obtain ⟨r,le,d,f,g,q⟩ := first_order (p:=p) hn eq
  rw [order_eq hn]
  let v := multiplicity p n
  let t := (v-r-eps p)/2
  let h := r+2*t
  change r ≤ v at le
  have lh : h ≤ v := by unfold h t;omega
  have high : v ≤ h+eps p+1 := by unfold h t;omega
  have pos := (Fact.out : p.Prime).pos
  refine ⟨h,lh,high,shiftArg p t x,shiftArg p t y,shiftArg p t z,
    scaled_dvd t d,scaled_dvd t f,scaled_dvd t g,?_,?_⟩
  · rw [show a*(shiftArg p t x)^2+b*(shiftArg p t y)^2+c*(shiftArg p t z)^2 =
        (p^t)^2*n by rw [← eq];unfold shiftArg;ring]
    by_cases zero : t=0
    · rw [zero,pow_zero,one_pow,one_mul]
    have div : p^(h+eps p) ∣ n := (multiplicity_dvd_iff_le hn).mpr (by
      change h+eps p ≤ v
      unfold h
      unfold t at *
      omega)
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div _)).trans
      (Nat.modEq_zero_iff_dvd.mpr div).symm
  rcases q with l|l|l
  · exact Or.inl (scaled_exact t pos l)
  · exact Or.inr (Or.inl (scaled_exact t pos l))
  · exact Or.inr (Or.inr (scaled_exact t pos l))

theorem detect (hp : p ∈ Places) (hn : n ≠ 0) (eq : a*x^2+b*y^2+c*z^2=n) :
    TestAt p n a b c := by
  obtain ⟨h,lo,hi,i,j,k,d,f,g,e,E⟩ := window (p:=p) hn eq
  obtain ⟨s,hs⟩ := sample_term hp d
  obtain ⟨t,ht⟩ := sample_term hp f
  obtain ⟨u,hu⟩ := sample_term hp g
  refine ⟨⟨orderAt p n-h,by omega⟩,s,t,u,?_⟩
  dsimp only
  rw [Nat.sub_sub_self lo]
  refine ⟨((hs.add ht).add hu).symm.trans e,?_⟩
  exact E.imp (exact_congr hs) (Or.imp (exact_congr ht) (exact_congr hu))

end Pollock.Table
