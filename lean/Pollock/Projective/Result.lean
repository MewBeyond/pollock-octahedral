module

public import Pollock.Projective.Bridge
public import Pollock.Projective.Cubic
public import Pollock.PositiveEight

/-! The smoothed prime argument gives positive indices throughout the
    large range. Its cutoff meets the small positive table directly. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open PrimeBox

theorem box_lower {n p u v : ℕ} (hp : 21500 ≤ p) (ho : p%2 = 1)
    (hpn : 100^3*p^3 ≤ 101^3*n) (budget : 10*(u^3+v^3) ≤ 7*p^3) :
    base p + (oct u + oct v) ≤ n := by
  have h := tiny (r := (u,v)) (by omega : 0 < p) budget
  obtain ⟨hu,hv⟩ : u < p ∧ v < p := h
  have lin : 10000*p ≤ p^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right p ((by decide : 10000 ≤ (100:ℕ)^2).trans
      (Nat.pow_le_pow_left (by omega) 2))
  have a := triple u
  have b := triple v
  unfold raw at a b
  linarith only [a,b,doubleBase ho,hu,hv,budget,lin,hpn,Nat.zero_le p]

theorem join {n p u v : ℕ} (hp : 21500 ≤ p) (pr : p.Prime)
    (hle : base p+(oct u+oct v) ≤ n)
    (h₄ : u+v ≡ n-base p [MOD 4]) (hr : raw u+raw v ≡ 3*(n-base p) [MOD p]) :
    base p+(oct u+oct v) ≡ n [MOD 4*p] := by
  have hc₄ := pr.coprime_iff_not_dvd.mpr (show ¬p ∣ 4 from fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    omega)
  have hc₃ := pr.coprime_iff_not_dvd.mpr (show ¬p ∣ 3 from fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega)
  have e : oct u+oct v ≡ n-base p [MOD 4*p] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc₄.symm).mp
    refine ⟨((oct_mod_four u).add (oct_mod_four v)).trans h₄,?_⟩
    apply Nat.ModEq.cancel_left_of_coprime hc₃
    rw [mul_add,triple,triple]
    exact hr
  simpa only [Nat.add_sub_of_le (show base p ≤ n by omega)] using e.add_left (base p)

open Strict in
theorem large (hw : Hasse) (bw : Bombieri) (d : Dusart) {n : ℕ} (hn : 10^13 ≤ n) :
    Strict.Sum 8 n := by
  obtain ⟨p,pr,hp,hnp,hpn⟩ := short d hn
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨u,v,hu,hv,hb,h₄,hr⟩ := cubic_find hw bw hp (n-base p)
  have ho := pr.eq_two_or_odd.resolve_left (by omega)
  have le := box_lower hp ho hpn hb
  have hm := join hp pr le h₄ hr.1
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp hm
  obtain ⟨r,he⟩ : ∃ r, p = 2*r+1 := ⟨p/2,by omega⟩
  obtain ⟨x,y,z,g⟩ := gauss k
  have h : base p+4*p*k ≤ p^3 := by omega
  have hx := Strict.tri_lt (x := x) he (by omega) h
  have hy := Strict.tri_lt (x := y) he (by omega) h
  have hz := Strict.tri_lt (x := z) he (by omega) h
  have a := asymmetric he hx.le hy.le hz.le
  rw [g] at a
  unfold asym at a
  have h₀ := push (push zero hv) hu
  have h₁ := push (push h₀ (Nat.sub_pos_of_lt hz)) (show 0 < r+1+z by omega)
  have h₂ := push (push h₁ (Nat.sub_pos_of_lt hy)) (show 0 < r+1+y by omega)
  have h₃ := push (push h₂ (Nat.sub_pos_of_lt hx)) (show 0 < r+1+x by omega)
  convert h₃ using 1
  omega

theorem positive (hw : Hasse) (bw : Bombieri) (d : Dusart) (n : ℕ) (hn : 221 ≤ n) :
    Strict.Sum 8 n := by
  rcases le_total n (10^13) with h|h
  · exact Strict.eight_small n hn h
  exact large hw bw d h

theorem weighted (hw : Hasse) (bw : Bombieri) (d : Dusart) (n : ℕ) : Rep 8 n := by
  rcases le_or_gt n 220 with h|h
  · exact (initial_seven n (by omega) (by omega)).pad
  exact Strict.forget (positive hw bw d n h)

end Pollock.Projective
