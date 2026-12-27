module

public import Pollock.Sharp.Chord

/-! Three chords suffice for the convex logarithm. On each piece the
    maximum of the continuing real quadratic bounds its restricted maximum. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Chandee (OddFactor exceptional)

theorem convex_log {p : ℕ} (hp : 1 < p) {u v x : ℝ} (hu : -2 ≤ u) (h : u < v)
    (hx : u ≤ x) (hy : x ≤ v) {f g : ℝ} (hf : localLog p u ≤ f) (hg : localLog p v ≤ g) :
    localLog p x ≤ f+(g-f)/(v-u)*(x-u) := by
  let t := (x-u)/(v-u)
  have a := den_pos hp hu
  have b := den_pos hp (hu.trans h.le)
  have c := den_pos hp (hu.trans hx)
  have hp' := sub_pos.mpr h
  have tl : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hp'.le
  have tr : t ≤ 1 := (div_le_one hp').mpr (by linarith)
  have e : (1-t)*den p u + t*den p v = den p x := by
    unfold t den
    field_simp
    ring
  have r := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr a) (Set.mem_Ioi.mpr b) (sub_nonneg.mpr tr) tl (by ring)
  simp only [smul_eq_mul,e] at r
  unfold localLog at *
  rw [Real.log_div (by norm_num) a.ne'] at hf
  rw [Real.log_div (by norm_num) b.ne'] at hg
  rw [Real.log_div (by norm_num) c.ne']
  have s : (g-f)/(v-u)*(x-u) = (g-f)*t := by unfold t; ring
  rw [s]
  linarith only [r,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr tr),
    mul_le_mul_of_nonneg_left hg tl]

theorem one_chord {p : ℕ} (hp : 1 < p) {u v f g a c : ℚ} {x : ℝ}
    (hc : 0 < (c:ℝ)) (hu : -2 ≤ u) (h : u < v) (hx : (u:ℝ) ≤ x) (hy : x ≤ v)
    (hf : localLog p u ≤ f) (hg : localLog p v ≤ g) :
    localLog p x + (a:ℝ)*x - c*(x^2-1) ≤ (chordMax u v f g a c:ℝ) := by
  have b := convex_log hp (by exact_mod_cast hu) (by exact_mod_cast h) hx hy hf hg
  have e := quadratic (x := x) (a := ((g:ℝ)-f)/(v-u)+a) hc
  unfold chordMax
  dsimp only
  push_cast
  linarith only [b,e]

theorem ramified {p : ℕ} (hp : p ∈ exceptional) {a c : ℚ} {r : ℝ}
    (hc : 0 < (c:ℝ)) (hr : |r| ≤ 2) :
    localLog p r + (a:ℝ)*r - c*(r^2-1) ≤ (ram p a c:ℝ) := by
  have g : 1 < p := by fin_cases hp <;> decide
  obtain ⟨e,d,m,s⟩ := log_ends hp
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  unfold ram
  rw [Rat.cast_max,Rat.cast_max]
  rcases le_total r (-1) with t|t
  · apply le_max_of_le_left
    apply one_chord g hc (by decide) (by decide) <;> push_cast <;> assumption
  · apply le_max_of_le_right
    rcases le_total r 0 with h|h
    · apply le_max_of_le_left
      apply one_chord g hc (by decide) (by decide) <;> push_cast <;> assumption
    · apply le_max_of_le_right
      apply one_chord g hc (by decide) (by decide) <;> push_cast <;> assumption

theorem positive_D {p : ℕ} (hp : p ∈ exceptional) : 0 < (lowD p 1:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₃,h₅,h₁,h₉⟩ := grid
  apply Rat.cast_pos.mpr
  fin_cases hp
  · exact h₃
  · exact h₅
  · exact h₁
  · exact h₉

theorem Kernels.bad_power (K : Kernels) {p k : ℕ} (hp : p ∈ exceptional) (hk : 0 < k)
    (hs : p^k < 1600) {r w t : ℝ} (hr : |r| ≤ 2) (hw : r^2-1 ≤ w)
    (ht : k = 1 → OddFactor p (r/2) t) :
    K.A 121 (p^k) k*r - K.D (p^k) k*w + (if k = 1 then Real.log t else 0)
      ≤ (bad p k:ℝ) := by
  have pe : 1 < p := by fin_cases hp <;> decide
  have hn : 1 < p^k := one_lt_pow₀ pe hk.ne'
  have ⟨a,A⟩ := K.central hn hk 121
  have ⟨c,C⟩ := K.reciprocal (k := k) hn hs
  have z := lowD_nonneg (p^k) k
  have y := mul_le_mul_of_nonneg_left hw (z.trans c)
  have e := inc a A (abs_le.mp hr).2 (by norm_num)
  have d := dec c C (show -(r^2-1) ≤ 1 by linarith [sq_nonneg r]) (by norm_num)
  unfold bad
  dsimp only
  by_cases h : k = 1
  · have b := comparison pe (ht h)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b
    have s : 0 < (lowD (p^k) k:ℝ) := by rw [h,pow_one]; exact positive_D hp
    have g := ramified (a := lowA 121 (p^k) k) hp s hr
    simp only [ite_eq_left h]
    push_cast
    linarith only [b,y,e,d,g]
  · have g := cap_bound (v := lowA 121 (p^k) k) z hr
    simp only [ite_eq_right h]
    push_cast
    linarith only [y,e,d,g]

end Pollock.Sharp
