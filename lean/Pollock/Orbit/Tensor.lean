module

public import Pollock.Orbit.Operator

/-! Tensoring the local eigenvalue identities by a finite sum.
    An exchange of one coordinate accounts for its exact multiplicity. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Tensor
open Finset Function

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X Y : ι → Type}
  [∀ i, Fintype (X i)]

def exchange (i : ι) (b : ((j : ι) → X j) × X i) : ((j : ι) → X j) × X i :=
  (update b.1 i b.2,b.1 i)

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem twice (i : ι) : Involutive (exchange (X := X) i) := by
  rintro ⟨b,x⟩
  simp [exchange,update_idem,update_eq_self]

theorem multiplicity (i : ι) (f : ((j : ι) → X j) → ℂ) :
    ∑ b : (j : ι) → X j, ∑ x : X i, f (update b i x) =
      Fintype.card (X i) * ∑ b, f b := by
  have h := Equiv.sum_comp (Involutive.toPerm _ (twice (X := X) i))
    (fun b => f b.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact h

variable (one : (i : ι) → Y i) (u : (i : ι) → X i → Y i)
  (f : ((j : ι) → Y j) → ℂ) (z : ι → ℂ)

def place (S : Finset ι) (b : (i : ι) → X i) (i : ι) : Y i :=
  if i ∈ S then u i (b i) else one i

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem insert_place (S : Finset ι) (i : ι) (b : (j : ι) → X j) (x : X i) :
    place one u (insert i S) (update b i x) = update (place one u S b) i (u i x) := by
  funext j
  by_cases e : j=i
  · subst j
    simp [place]
  simp [place,e]

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem outside (S : Finset ι) (i : ι) (hi : i ∉ S) (b : (j : ι) → X j) :
    update (place one u S b) i (one i) = place one u S b :=
  update_eq_self_iff.mpr (by simp [place,hi])

theorem partial_sum (ne : ∀ i, (Fintype.card (X i):ℂ) ≠ 0)
    (eigen : ∀ i (v : (j : ι) → Y j),
      ∑ x : X i, f (update v i (u i x)) = z i * f (update v i (one i))) (S : Finset ι) :
    ∑ b, f (place one u S b) =
      (∏ i ∈ S, z i / (Fintype.card (X i):ℂ)) * Fintype.card ((i : ι) → X i) * f one := by
  induction S using Finset.induction_on with
  | empty =>
    have h (b) : place one u ∅ b = one := by funext i;simp [place]
    simp [h]
  | @insert i S hi ih =>
    apply mul_left_cancel₀ (ne i)
    rw [← multiplicity i (fun b => f (place one u (insert i S) b))]
    simp_rw [insert_place,eigen,outside one u S i hi]
    rw [← mul_sum,ih,prod_insert hi]
    field_simp [ne i]

theorem combine (ne : ∀ i, 0 < Fintype.card (X i))
    (eigen : ∀ i (v : (j : ι) → Y j),
      ∑ x : X i, f (update v i (u i x)) = z i * f (update v i (one i))) :
    ∑ b : (i : ι) → X i, f (fun i => u i (b i)) = (∏ i, z i) * f one := by
  have nc (i) : (Fintype.card (X i):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne i).ne'
  have nn : ∏ i, (Fintype.card (X i):ℂ) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => nc i
  have t := partial_sum one u f z nc eigen univ
  have h (b) : place one u univ b = fun i => u i (b i) := by funext i;simp [place]
  simp_rw [h] at t
  rwa [prod_div_distrib,Fintype.card_pi,Nat.cast_prod,div_mul_cancel₀ _ nn] at t

end Pollock.Orbit.Tensor
