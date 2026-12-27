module

public import Pollock.Contour.Interval

/-! A primitive on the ray going to zero at infinity. The support of the
    smoothed prime sum is reduced from all primes and all exponents,
    and its primitive at the lower endpoint is exactly the polynomial
    bounded by the integer certificates. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee.Contour
open Poisson Real Set Finset Side Filter Topology

def Tail (v : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∃ P : ℝ → ℝ, (∀ u, HasDerivAt P (-f u) u) ∧ Tendsto P atTop (𝓝 0) ∧ P v = x

namespace Tail
variable {v x y : ℝ} {f g : ℝ → ℝ}

theorem zero (v : ℝ) : Tail v (fun _ => 0) 0 :=
  ⟨fun _ => 0,fun t => by simpa using hasDerivAt_const t (0:ℝ),tendsto_const_nhds,rfl⟩

theorem add (hf : Tail v f x) (hg : Tail v g y) :
    Tail v (fun t => f t + g t) (x+y) := by
  obtain ⟨P,hp,p,rfl⟩ := hf
  obtain ⟨Q,hq,q,rfl⟩ := hg
  exact ⟨fun t => P t+Q t,fun t => by simpa only [neg_add] using! (hp t).add (hq t),
    by simpa using p.add q,rfl⟩

theorem finite {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (z : ι → ℝ)
    (h : ∀ i ∈ s, Tail v (f i) (z i)) :
    Tail v (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero v
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem exponential {l : ℝ} (hl : 0 < l) (v c : ℝ) :
    Tail v (fun t => c*radius l t) (c*radius l v/l) := by
  refine ⟨fun t => c*radius l t/l,fun t => ?_,?_,rfl⟩
  · convert ((radius_deriv l t).const_mul c).div_const l using 1
    field_simp
  simpa using ((radius_zero hl).const_mul c).div_const l

theorem bound (h : Tail v f x) (H H' : ℝ → ℝ) (hd : ∀ t, v ≤ t → HasDerivAt H (H' t) t)
    (he : ∀ t, v < t → -H' t ≤ f t)
    (hz : ∃ z : ℝ → ℝ, Tendsto z atTop atTop ∧ Tendsto (H ∘ z) atTop (𝓝 0)) :
    H v ≤ x := by
  obtain ⟨P,hp,p,rfl⟩ := h
  have m : MonotoneOn (H-P) (Ici v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => H' t - -f t)
      (convex_Ici _) (fun t ht => ((hd t ht).sub (hp t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).sub (hp t)).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    linarith only [he t ht]
  have e : (H-P) v ≤ 0 - 0 := by
    obtain ⟨z,hu,hz⟩ := hz
    apply ge_of_tendsto (hz.sub (p.comp hu))
    filter_upwards [hu.eventually (eventually_ge_atTop v)] with t ht
    exact m self_mem_Ici ht ht
  simpa only [Pi.sub_apply,sub_zero,sub_nonpos] using e

end Tail

def factor (c : Coeff) (X p k : ℕ) :=
  2*c p k*L p*(1-L (p^k)/L X)/Real.sqrt (p^k:ℕ)

def cut (c : Coeff) (X : ℕ) (u : ℝ) (i : ℕ × ℕ) :=
  let p := i.1
  let k := i.2+1
  if p.Prime ∧ p^k ≤ X then factor c X p k * radius (L (p^k)) u else 0

def used (X : ℕ) := insert 2 ((range (X+1)).filter (fun p => 2 < p ∧ p.Prime))

variable (c : Coeff) {X p k : ℕ}

theorem prime_mem (hp : p.Prime) (h : p ≤ X) : p ∈ used X := by
  rw [used,Finset.mem_insert,mem_filter,Finset.mem_range]
  rcases eq_or_lt_of_le hp.two_le with e|e
  · exact Or.inl e.symm
  exact Or.inr ⟨by omega,e,hp⟩

theorem mem_prime (h : p ∈ used X) : p.Prime := by
  rw [used,Finset.mem_insert,mem_filter] at h
  rcases h with rfl|h
  · decide
  exact h.2.2

theorem support (h : X ≤ 4000) (u : ℝ) :
    HasSum (cut c X u) (∑ i ∈ used X ×ˢ range 12, cut c X u i) := by
  apply hasSum_sum_of_ne_finset_zero
  rintro ⟨p,j⟩ ht
  by_cases ok : p.Prime ∧ p^(j+1) ≤ X
  · exact False.elim (ht (mem_product.mpr ⟨prime_mem ok.1
      ((Nat.le_self_pow (by omega : j+1 ≠ 0) p).trans ok.2),
      mem_range.mpr (by have := power_cut ok.1.two_le h ok.2;omega)⟩))
  simp [cut,ok]

theorem primitive (hx : 1 < X) (hp : p.Prime) (hk : 0 < k) :
    factor c X p k * radius (L (p^k)) (a X) / L (p^k) = c p k * V X (p^k) k := by
  have ht := Lpos hp.one_lt
  have hl := Lpos hx
  have ht' := hp.pos
  unfold factor radius a V z
  rw [show 1/(2*L X) * L (p^k) = L (p^k)/(2*L X) by ring,exp_neg,Lpow]
  field_simp

theorem cut_tail (hx : 1 < X) (h : X ≤ 4000) :
    Tail (a X) (fun t => ∑' i, cut c X t i) (polynomial c X) := by
  have pe : polynomial c X = ∑ p ∈ used X, atPrime c X p := by
    rw [used,sum_insert (by simp),sum_filter]
    rfl
  simp_rw [pe, (support c h _).tsum_eq,sum_product]
  refine Tail.finite (used X) (fun p t => ∑ j ∈ range 12, cut c X t (p,j))
    (atPrime c X) ?_
  intro p hp
  have pr := mem_prime hp
  unfold atPrime
  refine Tail.finite (range 12) (fun j t => cut c X t (p,j)) _ ?_
  intro j _
  simp only [cut,pr,true_and]
  split
  · rw [← primitive c hx pr (Nat.succ_pos j)]
    exact Tail.exponential (Lpos (one_lt_pow₀ pr.one_lt (Nat.succ_ne_zero j))) _ _
  exact Tail.zero _

end Pollock.Chandee.Contour
