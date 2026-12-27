module

public import Pollock.Torus.Parity
public import Pollock.Torus.Lines

/-! The marked subgroup and its fixed vector for the concrete rotation group. -/
@[expose] public section
noncomputable section
namespace Pollock.Dyadic
open Pollock.Lattice

theorem surjective : Function.Surjective action := by
  intro σ
  obtain ⟨g,hg⟩ := transitive (σ 0)
  obtain ⟨s,h0,h1,h2⟩ := swap_exists
  let τ := (action g)⁻¹*σ
  have t : τ 0 = 0 := by
    dsimp only [τ]
    rw [Equiv.Perm.mul_apply,← hg,← Equiv.Perm.mul_apply,inv_mul_cancel]
    rfl
  have a : τ 1 ≠ τ 0 := fun e => (by decide : (1:Fin 3) ≠ 0) (τ.injective e)
  have b : τ 2 ≠ τ 0 := fun e => (by decide : (2:Fin 3) ≠ 0) (τ.injective e)
  have c : τ 1 ≠ τ 2 := fun e => (by decide : (1:Fin 3) ≠ 2) (τ.injective e)
  have e : action g*τ = σ := mul_inv_cancel_left _ _
  rcases (show (τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 1 = 2 ∧ τ 2 = 1) by omega) with
    ⟨u,v⟩|⟨u,v⟩
  · have r : τ = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact t
      · exact u
      · exact v
    exact ⟨g,by rwa [r,mul_one] at e⟩
  · have r : τ = action s := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact t.trans h0.symm
      · exact u.trans h1.symm
      · exact v.trans h2.symm
    exact ⟨g*s,by rw [map_mul,← r];exact e⟩

theorem line_eq (v : B) : inLine 2 v ↔ v = modp zeroV ∨ v = ray 0 := by
  constructor
  · rintro ⟨c,rfl⟩
    rcases (by decide +kernel : ∀ b : ZMod 2, b = 0 ∨ b = 1) c with rfl|rfl
    · left
      apply extV <;> simp [scale,modp,zeroV]
    right
    apply extV <;> simp [scale,ray,lineVector]
  · rintro (rfl|rfl)
    · exact ⟨0,by apply extV <;> simp [modp,scale,zeroV]⟩
    exact ⟨1,by apply extV <;> simp [ray,lineVector,scale]⟩

def marked (f : rotations) := action f 0 = 0

theorem preserves (f : rotations) (hf : marked f) (x : W) (hx : good x) : good (f.val x) := by
  rw [local_line (by decide : 2 ∣ 7410),line_eq] at hx ⊢
  rcases hx with hx|hx
  · left
    simpa only [fixes_zero] using (parity_iff f x zeroV).mpr hx
  right
  exact (acts f hx).trans (congrArg ray hf)

theorem marked_iff (f : rotations) : marked f ↔ ∀ x, good x ↔ good (f.val x) := by
  constructor
  · intro h x
    refine ⟨preserves f h x,fun hx => ?_⟩
    have t : marked f⁻¹ := by
      unfold marked at *
      rw [map_inv]
      exact (Equiv.symm_apply_eq (action f)).mpr h.symm
    have w := preserves _ t _ hx
    change good (f.val⁻¹ (f.val x)) at w
    rwa [← Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply] at w
  · intro h
    have t : good (lift 0) := by
      rw [local_line (by decide : 2 ∣ 7410),line_eq,reduce_lift]
      exact .inr rfl
    have y := (h _).mp t
    rw [local_line (by decide : 2 ∣ 7410),line_eq,acts f (reduce_lift 0)] at y
    have eq := y.resolve_left (weight _).2
    exact Function.LeftInverse.injective label_ray eq

structure Representation (M : Type) [AddCommGroup M] [Module ℂ M] where
  ρ : rotations →* Module.End ℂ M
  simple : ∀ U : Submodule ℂ M, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U ≠ ⊥ → U = ⊤
  v : M
  ne : v ≠ 0
  fixed : ∀ g : rotations, (∀ x, good x ↔ good (g.val x)) → ρ g v = v

def Representation.lines {M : Type} [AddCommGroup M] [Module ℂ M] (R : Representation M) :
    Torus.Lines.Action rotations M where
  σ := action
  ρ := R.ρ
  transitive := transitive
  swap := swap_exists
  simple := R.simple
  v := R.v
  ne := R.ne
  fixed g h := R.fixed g ((marked_iff g).mp h)

end Pollock.Dyadic
