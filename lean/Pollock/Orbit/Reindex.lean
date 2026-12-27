module

public import Pollock.Orbit.Dictionary

/-! Changing an integral basis permutes all first neighbors. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Split Matrix
namespace Reindex
variable {p m : ℕ} [Fact p.Prime] {A : M ℤ_[p]}

theorem hermite (h : IsUnit A.det) (i : Index p) :
    ∃ j : Index p, ∃ B : M ℤ_[p], IsUnit B.det ∧
      A * i.matrix ℤ_[p] = j.matrix ℤ_[p] * B := by
  have t : (A * i.matrix ℤ_[p]).det = (p:ℤ_[p])^1*(↑h.unit:ℤ_[p]) := by
    rw [det_mul,Index.determinant,pow_one,mul_comm,IsUnit.unit_spec]
  have w := (Hermite.cosets _ _ t).exists
  rw [pow_one] at w
  obtain ⟨j,B,hu,e⟩ := w
  exact ⟨j,B⁻¹,isUnit_nonsing_inv_det _ hu,by rw [← e,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]⟩

theorem different {i j : Index p} {B : M ℤ_[p]}
    (e : i.matrix ℤ_[p]*B = j.matrix ℤ_[p]) : i = j := by
  have t : ∀ i j : Index (p^1), i.matrix ℤ_[p]*B = j.matrix ℤ_[p] → i = j :=
    fun _ _ => Hermite.unique
  rw [pow_one] at t
  exact t _ _ e

theorem permute (h : IsUnit A.det) :
    ∃ σ : Equiv.Perm (Index p), ∀ i, ∃ B : M ℤ_[p], IsUnit B.det ∧
      A * i.matrix ℤ_[p] = (σ i).matrix ℤ_[p] * B := by
  choose f B b e using hermite h
  have inj : Function.Injective f := by
    intro i j eq
    apply different (B := (B i)⁻¹ * B j)
    apply ((isUnit_iff_isUnit_det A).mpr h).mul_right_inj.mp
    rw [← Matrix.mul_assoc,e,e,eq,Matrix.mul_assoc,← Matrix.mul_assoc (B i),
      mul_nonsing_inv _ (b i),Matrix.one_mul]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i => ⟨_,b i,e i⟩⟩

theorem live (i : Index p) : (i.matrix ℤ_[p]).det ≠ 0 := by
  rw [Index.determinant]
  exact Nat.cast_ne_zero.mpr i.positive.ne'

def arrow (D : Data ℤ_[p]) (i : Index p) := D.send _ (live i)

theorem exchange (D : Data ℤ_[p]) (C : Catalogue m) (ho : p%2=1) (hm : ¬p ∣ m)
    (u) (hu : u ∈ C.U p) :
    ∃ σ : Equiv.Perm (Index p), ∀ i, ∃ t ∈ C.U p, u * arrow D i = arrow D (σ i)*t := by
  obtain ⟨A,h,rfl⟩ := D.all_units C ho hm u hu
  obtain ⟨σ,e⟩ := permute h
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨B,b,w⟩ := e i
  refine ⟨_,D.inside C ho hm b,?_⟩
  have h₁ : (A * i.matrix ℤ_[p]).det ≠ 0 := by rw [det_mul];exact mul_ne_zero h.ne_zero (live _)
  have h₂ : ((σ i).matrix ℤ_[p] * B).det ≠ 0 := by rwa [← w]
  unfold arrow
  rw [← D.times _ _ h₁,← D.times _ _ h₂]
  simp only [w]

end Reindex

end Pollock.Orbit
