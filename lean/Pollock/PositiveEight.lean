module

public import Pollock.Eight
public import Pollock.StrictSmall

/-! Exact classification with eight strictly positive indices.
    No prime estimates or external numerical tables enter this argument. -/
@[expose] public section
namespace Pollock

namespace Strict

theorem push {k n i : ℕ} (h : Sum k n) (hi : 0 < i) : Sum (k+1) (oct i+n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact add h j

theorem tri_lt {p r x k : ℕ} (hp : p = 2*r+1) (hx : tri x ≤ k)
    (h : base p+4*p*k ≤ p^3) : x < r := by
  have hd := doubleBase (show p%2 = 1 by omega)
  have he : p*(8*k+1) < p*p^2 := by linarith only [hd,h,show 0 < p by omega]
  have hs := lt_of_mul_lt_mul_left he (Nat.zero_le p)
  have hl : (2*x+1)^2 < p^2 := by rw [tri_square]; omega
  by_contra! hn
  exact hl.not_ge (Nat.pow_le_pow_left (by omega) 2)

theorem big (n : ℕ) (hn : 10000000000000 ≤ n) : Sum 8 n := by
  obtain ⟨p,u,v,hu,hv,ho,le,hmod,hmax⟩ := box n hn
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp hmod
  obtain ⟨r,hp⟩ : ∃ r, p = 2*r+1 := ⟨p/2,by omega⟩
  obtain ⟨x,y,z,g⟩ := gauss k
  have h : base p+4*p*k ≤ p^3 := by omega
  have hx := tri_lt (x := x) hp (by omega) h
  have hy := tri_lt (x := y) hp (by omega) h
  have hz := tri_lt (x := z) hp (by omega) h
  have a := asymmetric hp hx.le hy.le hz.le
  rw [g] at a
  unfold asym at a
  have h₀ := push (push zero hv) hu
  have h₁ := push (push h₀ (Nat.sub_pos_of_lt hz)) (show 0 < r+1+z by omega)
  have h₂ := push (push h₁ (Nat.sub_pos_of_lt hy)) (show 0 < r+1+y by omega)
  have h₃ := push (push h₂ (Nat.sub_pos_of_lt hx)) (show 0 < r+1+x by omega)
  convert h₃ using 1
  omega

theorem eight_small : Range 8 221 10000000000000 := by
  have a := interval 8 27 221 14176 (by decide) (by decide +kernel)
  have b := interval 5 53 14174 100000 (by decide) (by decide +kernel)
  have c := greedy b 207 (by decide) (by decide)
  have d := greedy c 1732 (by decide) (by decide)
  have e := greedy d 41652 (by decide) (by decide)
  intro n hn hu
  rcases le_or_gt n 14176 with hi|hi
  · exact a n hn hi
  · exact e n hi (hu.trans (by decide))

def exceptions8 : Finset ℕ :=
  {1,2,3,4,5,6,7,9,10,11,12,14,15,16,17,19,20,21,22,24,25,27,29,
   30,32,34,35,37,39,40,42,45,47,50,52,53,55,57,58,60,63,65,68,70,
   73,75,78,83,88,91,93,96,101,106,111,118,129,131,136,144,149,154,
   167,172,197,210,215,220}

set_option maxRecDepth 4096 in
theorem exceptions8_size : exceptions8.card = 68 ∧ 220 ∈ exceptions8 ∧
    ∀ n ∈ exceptions8, 0 < n ∧ n ≤ 220 := by decide +kernel

end Strict

theorem theorem1_positive (n : ℕ) (hn : 221 ≤ n) :
    ∃ f : Fin 8 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i) := by
  rcases le_total n 10000000000000 with h|h
  · exact Strict.eight_small n hn h
  · exact Strict.big n h

set_option maxRecDepth 4096 in
theorem theorem1_exact (n : ℕ) (hn : 1 ≤ n) :
    ¬ Strict.Sum 8 n ↔ n ∈ Strict.exceptions8 := by
  by_cases h : n ≤ 220
  · have t : ∀ i : Fin 221, 1 ≤ i.val →
        ((Strict.tablePos 6 8).testBit i.val ≠ true ↔ i.val ∈ Strict.exceptions8) := by
      decide +kernel
    rw [← Strict.positive_exact 8 6 n (h.trans_lt (by decide))]
    exact t ⟨n,by omega⟩ hn
  · exact iff_of_false (not_not.mpr (theorem1_positive n (by omega)))
      (fun e => h (Strict.exceptions8_size.2.2 n e).2)

theorem sharp_eight : ¬ Strict.Sum 8 220 :=
  (theorem1_exact 220 (by decide)).mpr Strict.exceptions8_size.2.1

end Pollock
