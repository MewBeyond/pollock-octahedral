module

public import Pollock.Sharp.Beta

/-! Enclosures of the central and reciprocal coefficients at a prime power.
    The factors of 1/k are included in both. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Chandee (root root_pos root_comparison scale_pos)

def Kernels.A (K : Kernels) (X n k : ℕ) : ℝ :=
  if n < X then K.kernel (unitRatio X n) / (k*Real.sqrt n) else 0

def Kernels.edge (K : Kernels) (n : ℕ) (z : ℝ) : ℝ :=
  1+z/(1+z)/20-(n:ℝ)/1600*(z/(2-z)+z/(3-z)/20)+K.E n z/1600

def Kernels.D (K : Kernels) (n k : ℕ) : ℝ :=
  K.edge n (unitRatio 1600 n) / ((n:ℝ)*k)

theorem Kernels.kernel_nonneg (K : Kernels) {z : ℝ} (h : 0 < z) (e : z ≤ 1) :
    0 ≤ K.kernel z := by
  have h₁ := (K.bounds z h 0).1
  have h₂ := (K.bounds (2-z) (by linarith) 0).1
  have hp : 0 < 2-z := by linarith
  have hl : 0 ≤ 1-z := by linarith
  unfold kernel
  positivity

theorem Kernels.central (K : Kernels) {n k : ℕ} (hn : 1 < n) (hk : 0 < k) (X : ℕ) :
    (lowA X n k:ℝ) ≤ K.A X n k ∧ K.A X n k ≤ (highA X n k:ℝ) := by
  by_cases hx : n < X
  · obtain ⟨a,b,c,d⟩ := interval hn hx
    have h₁ := K.lower_core (lower_nonneg ..) a b (upper_le ..) c
    have h₂ := K.upper_core (lower_nonneg ..) a b (upper_le ..) c
    have hp := K.kernel_nonneg c d
    have h₃ := hp.trans h₂
    have pos := root_pos (by omega : 0 < n)
    have hn' : 0 < n := by omega
    have hs := scale_pos
    have ⟨r,s⟩ := root_comparison n
    simp only [lowA,highA,A,ite_eq_left hx]
    push_cast
    rw [show K.kernel (unitRatio X n)/((k:ℝ)*Real.sqrt n) =
        K.kernel (unitRatio X n)*Chandee.scale /
        ((k:ℝ)*(Real.sqrt n*Chandee.scale)) from by field_simp]
    constructor
    · have hpos : 0 < (k:ℝ)*(Real.sqrt n*Chandee.scale) := by positivity
      rw [div_le_div_iff₀ (by positivity) hpos]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
        (Nat.cast_nonneg _)) hpos.le).trans (by gcongr)
    · gcongr
  · simp [lowA,highA,A,hx]

theorem fraction_mono {z a : ℝ} (ap : 0 ≤ a) (h : a ≤ z) (hz : z ≤ 1) :
    a/(1+a) ≤ z/(1+z) ∧ a/(2-a) ≤ z/(2-z) ∧ a/(3-a) ≤ z/(3-z) := by
  have he : 0 ≤ z := ap.trans h
  refine ⟨?_,?_,?_⟩
  all_goals rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

theorem Kernels.edge_bounds (K : Kernels) {n : ℕ} (hn : 1 < n) (hx : n < 1600) :
    (max 0 (firstTwo n (lower 1600 n) (upper 1600 n)):ℚ) ≤
      K.edge n (unitRatio 1600 n) ∧
    K.edge n (unitRatio 1600 n) ≤
      (↑(firstTwo n (upper 1600 n) (lower 1600 n)+1/400:ℚ):ℝ) := by
  obtain ⟨a,b,c,d⟩ := interval hn hx
  have ap : (0:ℝ) ≤ lower 1600 n := Rat.cast_nonneg.mpr (lower_nonneg ..)
  have b1 : (upper 1600 n:ℝ) ≤ 1 := by exact_mod_cast upper_le 1600 n
  obtain ⟨f,g,h⟩ := fraction_mono ap a d
  obtain ⟨i,j,l⟩ := fraction_mono c.le b b1
  obtain ⟨v,w⟩ := K.tail n (by omega) hx.le _ c d
  have nn : (0:ℝ) ≤ n/1600 := by positivity
  have he : 0 ≤ K.edge n (unitRatio 1600 n) := by
    have hu : (n:ℝ)/1600 ≤ 1 := by
      rw [div_le_iff₀ (by norm_num),one_mul]
      exact_mod_cast hx.le
    have hh := fraction_mono c.le d (le_refl _)
    have h' : unitRatio 1600 n/(2-unitRatio 1600 n) ≤ 1 := by
      norm_num at hh
      exact hh.2.1
    have hh' : unitRatio 1600 n/(3-unitRatio 1600 n) ≤
        unitRatio 1600 n/(1+unitRatio 1600 n) := by
      gcongr; linarith
    have hz : 0 < 1+unitRatio 1600 n := by linarith
    have hq := mul_le_mul_of_nonneg_left (add_le_add h'
      (div_le_div_of_nonneg_right hh' (show (0:ℝ) ≤ 20 by norm_num))) nn
    unfold edge
    linarith only [v,hq,mul_le_mul_of_nonneg_right hu
      (show 0 ≤ 1+unitRatio 1600 n/(1+unitRatio 1600 n)/20 by positivity)]
  unfold firstTwo
  push_cast
  refine ⟨max_le he ?_,?_⟩
  · unfold edge
    linarith only [v,f,mul_le_mul_of_nonneg_left j nn,mul_le_mul_of_nonneg_left l nn]
  · unfold edge
    linarith only [w,i,mul_le_mul_of_nonneg_left g nn,mul_le_mul_of_nonneg_left h nn]

theorem Kernels.reciprocal (K : Kernels) {n k : ℕ} (hn : 1 < n) (hx : n < 1600) :
    (lowD n k:ℝ) ≤ K.D n k ∧ K.D n k ≤ (highD n k:ℝ) := by
  obtain ⟨a,b⟩ := K.edge_bounds hn hx
  unfold lowD highD D
  push_cast at *
  constructor <;> gcongr

theorem lowD_nonneg (n k : ℕ) : (0:ℝ) ≤ lowD n k := by
  exact Rat.cast_nonneg.mpr (div_nonneg (le_max_left ..) (by positivity))

end Pollock.Sharp
