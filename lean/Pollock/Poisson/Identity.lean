module

public import Pollock.Poisson.Spectrum
public import Pollock.Poisson.Support

/-! Two identities with the original complex zeros and actual gamma
    shifts. Apply the critical-line hypothesis, subtract, then compare
    and integrate. The input traces include no critical-line assertion. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Side Sharp

/-- The Guinand–Weil identity on precisely the list of zeros used
    in the partial fractions identity. -/
structure Formula {s : Side} {A : Arch s} {conductor : ℝ} {F : ℂ → ℂ}
    (S : Spectrum A conductor F) (X : ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  weil : ∀ a, s.start < a → ∃ P G : ℝ,
    HasSum (primeTerm c (s.transform (L X) a)) P ∧
    HasSum (A.term (s.transform (L X) a)) G ∧
    HasSum (fun j => (test s (L X) a ((S.z j - 1/2)/Complex.I)).re)
      ((conductor+A.base)*s.transform (L X) a 0 + G - P)

/-- The parameter conductor is exactly half the log of the finite
    conductor. The local coefficient c p k is the full power sum. -/
structure Trace {s : Side} (A : Arch s) (X : ℕ) (conductor : ℝ) (F : ℂ → ℂ)
    (c : ℕ → ℕ → ℝ) where
  spectrum : Spectrum A conductor F
  regular : Regular F
  formula : Formula spectrum X c

variable {s : Side} {A : Arch s} {X : ℕ} {conductor cap : ℝ}
  {F : ℂ → ℂ} {c : ℕ → ℕ → ℝ}

theorem Trace.difference (T : Trace A X conductor F c)
    (g : CriticalLine F) (hx : 1 < X) (hu : X ≤ 1600) (a : ℝ) (ha : s.start < a) :
    ∃ G, HasSum (A.term (s.transform (L X) a)) G ∧
      HasSum (fun j => s.gap (L X) a (T.spectrum.z j).im)
        ((conductor+A.base)*s.mass (L X) a +
          s.sign*(A.atRay a-A.base-G) + s.sign*realSlope F a + primes s X c a) := by
  have hl := Chandee.Lpos hx
  have hp := (start_nonneg s).trans_lt ha
  obtain ⟨P,G,hp₁,hg,hw⟩ := T.formula.weil a ha
  have h := T.spectrum.real_sum g hp (to_right g T.regular.boundary hp)
  refine ⟨G,hg,?_⟩
  have t := prime_sum c s a (by omega) hu hp₁
  rw [← at_zero s hl hp,← t]
  convert ((h.sub hw).mul_left s.sign).congr_fun
    (g := fun j => s.gap (L X) a (T.spectrum.z j).im) (fun j => ?_) using 1
  · simp only [Side.loss,mul_zero,neg_zero,exp_zero]
    ring
  have hz := T.spectrum.critical g j
  rw [ordinate hz,real_test s hl hp,Complex.ofReal_re]
  rfl

theorem Trace.point (T : Trace A X conductor F c) (g : CriticalLine F)
    (upper : conductor ≤ cap) (hx : 1 < X) (hu : X ≤ 1600) (a : ℝ) (ha : s.start < a) :
    -s.sign * realSlope F a ≤
      (cap+A.base)*s.mass (L X) a + A.moment*s.slope (L X) a +
        primes s X c a := by
  have hl := Chandee.Lpos hx
  have hp := (start_nonneg s).trans_lt ha
  obtain ⟨_,hg,hd⟩ := T.difference g hx hu a ha
  have h := HasSum.nonneg (fun _ => gap_nonneg s hl hp _) hd
  have r := A.line hl hp hg
  have e := mul_le_mul_of_nonneg_right upper (mass_pos s hl hp).le
  linarith only [h,r,e]

theorem Trace.estimate (T : Trace A X conductor F c) (g : CriticalLine F)
    (h₀ : along F s.start ≠ 0) (upper : conductor ≤ cap) (hx : 1 < X) (hu : X ≤ 1600)
    {U V P : ℝ} (u : Eval s.start (s.mass (L X)) U) (v : Eval s.start (s.slope (L X)) V)
    (p : Eval s.start (primes s X c) P) :
    s.sign*logAbs F s.start ≤ (cap+A.base)*U + A.moment*V + P :=
  integrate_ray s T.regular.entire (ray g T.regular.boundary h₀) T.regular.limit
    (((u.scale _).add (v.scale _)).add p) (T.point g upper hx hu)

theorem central_value {b : Chandee.Coeff} (hx : 1 < X) (hu : X ≤ 1600)
    (T : Trace .standard X conductor F (fun p k => 2*b p k)) (g : CriticalLine F)
    (hn : F (1/2) ≠ 0) (upper : conductor ≤ cap) :
    Real.log ‖F (1/2)‖ ≤ centralCost X cap + sumAll (stdTerm Series.concrete X b) := by
  have hl := Chandee.Lpos hx
  have h₀ : along F central.start ≠ 0 := by simpa [along,start] using hn
  have h := T.estimate g h₀ upper hx hu (central_mass hl) (central_slope hl) (central_primes X b)
  rw [Arch.central_base,Arch.central_moment] at h
  simp only [sign,start,one_mul,logAbs,along,Complex.ofReal_zero,add_zero] at h
  unfold centralCost growth
  convert h using 1
  ring

theorem edge_value {B : Arch .edge} {b : ℕ → ℝ}
    (T : Trace B 1600 conductor F (fun p k => b (p^k)))
    (g : CriticalLine F) (upper : conductor ≤ cap) :
    -Real.log ‖F 1‖ ≤ edgeRate*cap + sumAll (negTerm Series.concrete b) := by
  have z : (1:ℂ)/2+((1/2:ℝ):ℂ) = 1 := by norm_num
  have h₀ : along F edge.start ≠ 0 := by
    rw [along,start,z]
    simpa using T.regular.boundary 1 le_rfl
  have h := T.estimate g h₀ upper (by decide) le_rfl edge_mass edge_slope (edge_primes b)
  obtain ⟨a,v⟩ := edge_bounds B.edgeData
  have u : 0 ≤ edgeRate := (Eval.zero _).mono edge_mass
    fun _ ha => (mass_pos _ bandwidth_pos (by linarith)).le
  have t : 0 ≤ edgeMoment := (Eval.zero _).mono edge_slope
    fun _ ha => slope_nonneg _ bandwidth_pos (by linarith)
  have hu := mul_le_mul_of_nonneg_right a u
  have hv := mul_le_mul_of_nonneg_right v t
  have hm := mul_le_mul_of_nonneg_left edge_moment_bound (Nat.cast_nonneg (α := ℝ) B.edgeData.d)
  have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) B.edgeData.d) u
  simp only [sign,start,neg_one_mul,logAbs,along,z] at h
  linarith only [h,hu,hv,hm,hs]

end Pollock.Poisson
