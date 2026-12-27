module

public import Pollock.Cusp.Shift

/-! Triangular Poisson summation in three variables. The phases on the
    right involve exactly the transpose of the inverse shear. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Real Complex

structure Pivots where
  r : ℝ
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  hr : 0 < r
  hs : 0 < s
  ht : 0 < t

abbrev Box3 := (ℤ × ℤ) × ℤ

namespace Pivots

variable (P : Pivots) {a : ℂ}

def tail (a : ℂ) (y z : ℝ) (p : ℤ × ℤ) :=
  bell a P.t (p.1+z) * bell a P.s (p.2+(y+P.w*(p.1+z)))

def slide (y z : ℝ) (p : ℤ × ℤ) :=
  P.u*(p.2+y)+P.v*(p.1+z)

def source (a : ℂ) (x y z : ℝ) (p : Box3) :=
  P.tail a y z p.1 * bell a P.r (p.2+(x+P.slide y z p.1))

def shift (k l : ℝ) := P.v*k + P.w*(l-P.u*k)

def target (a : ℂ) (x y z : ℝ) (p : Box3) :=
  (bell a⁻¹ P.r⁻¹ p.1.1 * wave p.1.1 x) *
  (bell a⁻¹ P.s⁻¹ (p.1.2-P.u*p.1.1) * wave p.1.2 y) *
  (bell a⁻¹ P.t⁻¹ (p.2-P.shift p.1.1 p.1.2) * wave p.2 z)

def scale (a : ℂ) := factor a P.r * factor a P.s * factor a P.t

theorem tail_sum (ha : 0 < a.re) (y z : ℝ) : Summable (P.tail a y z) :=
  shear ha P.hs (bell_sum ha P.ht z) (fun n : ℤ => y+P.w*(n+z))
    (by intro m n; exact norm_mul _ _)

theorem source_sum (ha : 0 < a.re) (x y z : ℝ) : Summable (P.source a x y z) :=
  shear ha P.hr (P.tail_sum ha y z) (fun p => x+P.slide y z p)
    (by intro p n; exact norm_mul _ _)

theorem target_sum (ha : 0 < a.re) (x y z : ℝ) : Summable (P.target a x y z) := by
  have h := inv_pos ha
  have e : Summable fun p : ℤ × ℤ =>
      (bell a⁻¹ P.r⁻¹ p.1 * wave p.1 x) * (bell a⁻¹ P.s⁻¹ (p.2-P.u*p.1) * wave p.2 y) := by
    apply shear h (inv_pos_of_pos P.hs) (bell_sum h (inv_pos_of_pos P.hr) 0)
      (fun k : ℤ => -(P.u*k))
    intro k l
    simp [sub_eq_add_neg]
  apply shear h (inv_pos_of_pos P.ht) e (fun p => -(P.shift p.1 p.2))
  intro p m
  simp [target,sub_eq_add_neg]

theorem partial_sum (ha : 0 < a.re) (y z : ℝ) (k : ℤ) :
    (∑' p, P.tail a y z p * wave k (P.slide y z p)) =
    factor a P.s * ∑' l : ℤ, (bell a⁻¹ P.s⁻¹ (l-P.u*k) * wave l y) *
      (factor a P.t * ∑' m : ℤ, bell a⁻¹ P.t⁻¹ (m-P.shift k l) * wave m z) := by
  let g (n : ℤ) := bell a P.t (n+z) * wave (P.v*k) (n+z)
  have hg : Summable g := Summable.of_norm_bounded (bell_sum ha P.ht z).norm
    (fun n => by simp [g])
  refine Eq.trans ?_ ((skew ha P.hs hg y (P.u*k) (fun n : ℤ => P.w*(n+z))).trans ?_)
  · refine tsum_congr fun p => ?_
    unfold g tail slide
    rw [wave_add,wave_mul,wave_mul]
    ring
  · congr 1
    refine tsum_congr fun l => ?_
    rw [← line ha P.ht z (P.shift k l)]
    congr 1
    refine tsum_congr fun m => ?_
    rw [wave_mul,shift,add_wave]
    unfold g
    ring

theorem transform (ha : 0 < a.re) (x y z : ℝ) :
    (∑' p, P.source a x y z p) = P.scale a * ∑' p, P.target a x y z p := by
  have e := skew ha P.hr (P.tail_sum ha y z) x 0 (P.slide y z)
  simp only [wave_zero,mul_one,sub_zero] at e
  unfold source
  rw [e, (P.target_sum ha x y z).tsum_prod, (P.target_sum ha x y z).prod.tsum_prod]
  simp_rw [P.partial_sum ha]
  unfold target scale
  simp only [tsum_mul_left]
  rw [← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun l => ?_
  ring

end Pivots
end Pollock.Waibel.Jacobi
