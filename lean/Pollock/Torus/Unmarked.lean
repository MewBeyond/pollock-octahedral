module

public import Pollock.Torus.Neighbor
public import Pollock.Torus.Tests

/-! A prime ramified in the quadratic field but unmarked on the
    quaternionic side. The two cosets are evaluated separately. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus

open MeasureTheory Orbit Alignment Pollock.Lattice Chandee

variable {p A D q m N : ℕ} [Fact p.Prime]

theorem Haar.Ramified.units (R : Haar.Ramified p D) :
    R.ν.real R.kernel = part D p := by
  rw [R.quotient,Haar.Order.normalize,Haar.Order.normalize,
    R.standard,div_one,R.extension.selfdual R.dual]

theorem Haar.Ramified.other (R : Haar.Ramified p D) :
    R.ν.real R.kernelᶜ = part D p := by
  rw [← R.shift,R.preserves.measureReal_preimage R.measurable.nullMeasurableSet,R.units]

theorem Factors.spherical (B : LocalData A D q) (hp : 2 < p) (hd : p ∣ D)
    (hn : p ∉ removed A) :
    raw B p (part D p * (1+rho p*B.c p 1)) = part D p := by
  have pr := (Fact.out : p.Prime)
  have hz (k : ℕ) (hk : 0 < k) : B.value (p^k) = 0 := by
    have hu : ¬ IsUnit (↑(p^k:ℕ) : ZMod D) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,dvd_pow_self _ hk.ne',hd⟩
    rw [LocalData.value,B.eta.map_nonunit hu,Complex.zero_re]
  have ht (k : ℕ) (hk : 0 < k) : 2*B.ct p k = 0 := by
    rw [B.twist_all p pr k hk,hz k hk,zero_mul,mul_zero]
  have hu := abs_le.mp ((B.spherical hp pr hn).traces (by decide : 0 < 1)).1
  rw [raw,empty _ _ hz,empty _ _ ht,one_mul,mul_one,adjoint,std,
    ite_eq_right hp.ne',ite_eq_right (B.good hp pr hn),
    ite_eq_right hp.ne',ite_eq_right (B.good hp pr hn)]
  have pos := pos_sign pr.one_lt hu.1
  calc
    _ = (quotient p (sphericalAdj p (B.c p 1)) (sphericalBase p (B.c p 1))) *
        (part D p*(1+rho p*B.c p 1))/2 := by unfold quotient;ring
    _ = _ := by rw [spherical_ratio pr.one_lt hu.1 hu.2]; field_simp

namespace CST

variable {C : Catalogue m} {y : V ℤ_[p]} {u : ℝ} {T : Test C D y}

structure Unmarked (T : Test C D y) (u : ℝ) where
  split : Split.Data ℤ_[p]
  localAction : Neighbor p T.vector u
  same : ∀ x, T.action (T.repr x).act T.vector =
    localAction.act (split.block (T.repr x).a (T.repr x).w) T.vector
  units : ∀ x, x ∈ T.R.kernel ↔ IsUnit (T.repr x).a

namespace Unmarked

variable (S : Unmarked T u)
include S

theorem unit_case (hp : p ∣ N) (hy : sqn y = N) {x : T.R.Ω} (hx : x ∈ T.R.kernel) :
    T.coefficient x = 1 := by
  have h := (S.units x).mp hx
  have hz : PadicInt.toZMod (N:ℤ_[p]) = 0 := by
    rw [map_natCast,ZMod.natCast_eq_zero_iff]; exact hp
  have hu : IsUnit (S.split.block (T.repr x).a (T.repr x).w).det := by
    rw [S.split.determinant,T.pure,Centralizer.vector_norm,hy]
    apply unit_of_residue
    rw [map_add,map_mul,hz,mul_zero,add_zero]
    exact ((h.pow 2).map PadicInt.toZMod).ne_zero
  rw [Test.coefficient,S.same,S.localAction.fixed _ hu,div_self (inner_self_ne_zero.mpr T.ne)]

theorem other_case (hp : p ∣ N) (hf : Squarefree N) (hy : sqn y = N)
    {x : T.R.Ω} (hx : x ∉ T.R.kernel) : T.coefficient x = (rho p*u:ℝ) := by
  obtain ⟨w,hw,e⟩ := Centralizer.valuation_one (p := p) hf hp
  have no := mt (S.units x).mpr hx
  have hz := (T.primitive x).resolve_left no
  have hd := (reduced_zero (T.repr x).a).mp (by
    by_contra h
    exact no (unit_of_residue h))
  obtain ⟨a,ha⟩ := hd
  rw [Test.coefficient,S.same]
  apply S.localAction.first T.ne
  rw [S.split.determinant,T.pure,Centralizer.vector_norm,hy,e,ha]
  refine ⟨p*a^2+T.coord x ^2*w,unit_of_residue ?_,by ring⟩
  rw [map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add]
  exact (((hz.pow 2).mul hw).map PadicInt.toZMod).ne_zero

theorem evaluate (hp : p ∣ N) (hf : Squarefree N) (hy : sqn y = N) (hu : -1 ≤ u) :
    T.integral = part D p * (1+rho p*u) := by
  have h1 : ∀ x ∈ T.R.kernel, T.coefficient x = 1 :=
    fun _ hx => S.unit_case hp hy hx
  have h2 : ∀ x ∈ T.R.kernelᶜ, T.coefficient x = (rho p*u:ℝ) :=
    fun _ hx => S.other_case hp hf hy hx
  have s1 := (integrable_const (μ := T.R.ν.restrict T.R.kernel) (1:ℂ)).congr
    (ae_restrict_mem T.R.measurable |>.mono fun x h => (h1 x h).symm)
  have s2 := (integrable_const (μ := T.R.ν.restrict T.R.kernelᶜ) ((rho p*u:ℝ):ℂ)).congr
    (ae_restrict_mem T.R.measurable.compl |>.mono fun x h => (h2 x h).symm)
  have hv : Integrable T.coefficient T.R.ν := by
    rw [← integrableOn_univ,← Set.union_compl_self T.R.kernel,integrableOn_union]
    exact ⟨s1,s2⟩
  have he : (∫ x, T.coefficient x ∂T.R.ν) = ((part D p * (1+rho p*u):ℝ):ℂ) := by
    rw [← integral_add_compl T.R.measurable hv,
      setIntegral_congr_fun T.R.measurable h1,
      setIntegral_congr_fun T.R.measurable.compl h2,
      setIntegral_const,setIntegral_const,T.R.units,T.R.other]
    simp [Complex.real_smul]
    ring
  have hr : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpos := pos_sign (Fact.out : p.Prime).one_lt hu
  rw [Test.integral,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold part;positivity)]

end Unmarked
end CST
end Pollock.Torus
