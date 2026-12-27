module

public import Pollock.Gram.Local

/-! Small square tables and an overestimate for the image of a diagonal form. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
def Image (A : G) (k m : ℤ) (sq val : List ℤ) : Prop :=
  A.u=0 ∧ A.v=0 ∧ A.w=0 ∧ 0 < m ∧ (m ∣ 128 ∨ m ∣ 9 ∨ m ∣ 5) ∧
  (∀ i : Fin m.toNat, (i.val:ℤ)^2 % m ∈ sq) ∧
  ∀ x ∈ sq, ∀ y ∈ sq, ∀ z ∈ sq, k*(A.x*x + A.y*y + A.z*z)%m ∈ val

instance (A : G) (k m : ℤ) (sq val : List ℤ) : Decidable (Image A k m sq val) := by
  unfold Image
  infer_instance

variable {A : G} {n k m : ℤ} {sq val : List ℤ}

theorem Image.contains (t : Image A k m sq val) (hn : Local A n) : (k*n)%m ∈ val := by
  obtain ⟨u,v,w,pos,d,r,e⟩ := t
  have ex : ∃ s, A.q s ≡ n [ZMOD m] := by
    rcases d with d|d|d
    · obtain ⟨s,b⟩ := hn 2 (by decide) 7
      exact ⟨s,b.of_dvd d⟩
    · obtain ⟨s,b⟩ := hn 3 (by decide) 2
      exact ⟨s,b.of_dvd d⟩
    · obtain ⟨s,b⟩ := hn 5 (by decide) 1
      rw [pow_one] at b
      exact ⟨s,b.of_dvd d⟩
  obtain ⟨s,a⟩ := ex
  have f (x : ℤ) : x^2 % m ∈ sq := by
    rw [show x^2 % m = _%m from (res_eq pos x).pow 2]
    exact r _
  have g (x y : ℤ) : x*(y^2%m) ≡ x*y^2 [ZMOD m] :=
    Int.ModEq.mul_left _ (by unfold Int.ModEq;rw [Int.emod_emod])
  have i := ((g A.x s.a).add (g A.y s.b)).add (g A.z s.c)
  simp only [G.q,u,v,w,zero_mul,add_zero,mul_zero] at a
  rw [← show _%m = k*n%m from (i.trans a).mul_left k]
  exact e _ (f s.a) _ (f s.b) _ (f s.c)

end Pollock.Gram
