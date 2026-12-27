module

public import Pollock.Cusp.Tiles

/-! The unnormalized Petersson integral of the invariant density on
    the quotient. Every finite convex combination in the genus is allowed. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open MeasureTheory Real Set

def contribution (a : Average) (i : Row.Classes) :=
  ∫ x in Ioi (0:ℝ), horizontal a (Row.rep i.2) x

def petersson (a : Average) : ℝ :=
  let _ : Fintype (Row.Space 29640) := Fintype.ofEquiv _ Row.representatives
  ∑ c : Row.Space 29640, Tile.integral a c

theorem unfold_domain (a : Average) :
    petersson a = (rows.map (fun j =>
      ∑ i : Row.Coset 29640 (divisor j), contribution a ⟨j,i⟩)).sum := by
  unfold petersson
  let _ : Fintype (Row.Space 29640) := Fintype.ofEquiv _ Row.representatives
  change (∑ c : Row.Space 29640, Tile.integral a c) = _
  have h : (∑ c : Row.Space 29640, Tile.integral a c) = ∑ i, contribution a i :=
    Fintype.sum_equiv Row.representatives (contribution a) (Tile.integral a)
      (fun i => (Tile.integral_eq a (Row.rep i.2)).symm) |>.symm
  rw [h,Fintype.sum_sigma,← List.toFinset_finRange 64,
    List.sum_toFinset _ (List.nodup_finRange _)]
  rfl

theorem coset_integral (a : Average) (j : Fin 64) (i : Row.Coset 29640 (divisor j)) :
    contribution a ⟨j,i⟩ ≤ ((radical (divisor j):ℝ)*K)*87 := by
  let p := Row.rep i
  have h : (∫ x in Ioi (0:ℝ), horizontal a p x) ≤
      ∫ x in Ioi (0:ℝ), ((radical (p.c.gcd 29640):ℝ)*K)*integrand x :=
    setIntegral_mono_on (vertical a p) (Integrable.const_mul integrable _)
      measurableSet_Ioi fun _ hx => horizontal_bound a p hx
  rw [integral_const_mul,p.gcd] at h
  exact h.trans (mul_le_mul_of_nonneg_left integrate.le (by unfold K; positivity))

theorem petersson_bound (a : Average) : petersson a < 1890000000 := by
  let term (j : Fin 64) := count j * radical (divisor j)
  have h : petersson a ≤ (rows.map (fun j => (term j:ℝ) * (K*87))).sum := by
    rw [unfold_domain]
    refine List.sum_le_sum fun j _ => ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => coset_integral a j i)).trans ?_
    simp only [term,Finset.card_univ,Row.card,nsmul_eq_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  rw [List.sum_map_mul_right,show (rows.map (fun j => (term j:ℝ))).sum =
    ((rows.map term).sum:ℝ) by rw [Nat.cast_list_sum,List.map_map];rfl,
    show (rows.map term).sum = 56*59280 from cusp_totals.2] at h
  exact h.trans_lt (by norm_num [K])

end Pollock.Waibel
