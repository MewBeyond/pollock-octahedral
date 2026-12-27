module

public import Pollock.Projective.Normal

/-! Isolate the two classical estimates on smooth projective curves.
    All corrections in returning to the affine component are internal. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset PrimeBox

def Classified (p l : ℕ) [Fact p.Prime] : Prop :=
  Absolute p l ∧
  ∀ {K : Type} [Field K] [IsAlgClosed K] (i : ZMod p →+* K),
    (¬ p ∣ l → ∀ x y : K, Curve.singular (i l) x y ↔
      nodal p l ∧ x = i (atNode p l) ∧ y = i (atNode p l)) ∧
    (∃ a b : K, a ≠ b ∧ ∀ s : K, (1+s^2 = 0 ↔ s = a ∨ s = b) ∧
      (1+s^2 = 0 → 2*s ≠ 0)) ∧
    (∀ x y z : K, 4*x-2*y = 0 → 4*y-2*x = 0 → 2*z = 0 → x = 0 ∧ y = 0 ∧ z = 0)

def Hasse : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ l : ℕ, Classified p l → genus p l = 1 →
    |(((fibre p l).card:ℝ) + (infinity p l).card) - (p+1)| ≤ 2*Real.sqrt p

def Bombieri : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ l : ℕ, Classified p l → ∀ z w : ZMod p,
    ¬ (z = 0 ∧ w = 0) → Geometry l z w →
    ‖normalized l z w‖ ≤ 2*((genus p l:ℝ) + poles l z w - 1)*Real.sqrt p

variable {p : ℕ} [Fact p.Prime]

theorem classified (hp : 5 ≤ p) (l : ℕ) : Classified p l := by
  refine ⟨absolute hp l,?_⟩
  intro K _ _ i
  exact ⟨fun hl => singular_iff hp hl i,ordinary hp i,
    fun _ _ _ => Curve.conic_smooth (six_ext hp i)⟩

theorem smooth (hw : Hasse) : GenusOne := by
  intro p _ hp l _ hn hd
  have hg : genus p l = 1 := by simp [genus,nodal,hn,hd]
  have hs := abs_le.mp (hw p hp l (classified hp l) hg)
  have hi : ((infinity p l).card:ℝ) ≤ 3 := by exact_mod_cast infinity_le (p := p) l
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (infinity p l).card]

theorem affine (hw : Hasse) : HasseWeil := counts (smooth hw)

theorem uncorrected {l : ℕ} {z w : ZMod p}
    (h : 4 ≤ genus p l + poles l z w) :
    ¬ nodal p l ∧ (regular l z w).card = 0 ∧ genus p l + poles l z w ≤ 4 := by
  unfold genus poles degree at *
  by_cases e : p ∣ l <;> by_cases hn : nodal p l <;>
    simp only [e,hn,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,
      or_self,true_or,false_or,not_false_eq_true,true_and] at * <;> omega

theorem exp_bound (bw : Bombieri) (hp : 5 ≤ p) (l : ℕ) (z w : ZMod p)
    (hne : ¬ (z=0 ∧ w=0)) : ‖S l z w‖ ≤ 6*Real.sqrt p := by
  have e := bw p hp l (classified hp l) z w hne (geometry hp l hne)
  rw [normalized_eq hp] at e
  have hs := Real.sqrt_nonneg (p:ℝ)
  by_cases h : 4 ≤ genus p l + poles l z w
  · obtain ⟨hn,hr,hg⟩ := uncorrected h
    rw [correction,ite_eq_right hn,hr,Nat.cast_zero,add_zero,add_zero] at e
    have u : (genus p l:ℝ) + poles l z w ≤ 4 := by exact_mod_cast hg
    linarith only [e,mul_le_mul_of_nonneg_right u hs]
  have hg : (genus p l:ℝ) + poles l z w ≤ 3 := by
    exact_mod_cast (show genus p l + poles l z w ≤ 3 by omega)
  have hs' : 1 ≤ Real.sqrt p := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    simpa using (show (1:ℝ) ≤ p by exact_mod_cast (show 1 ≤ p by omega))
  have hr : ‖((regular l z w).card:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_natCast]
    exact_mod_cast regular_le l hne
  have hn := correction_norm l z w
  have h₁ := norm_sub_le (S l z w + correction l z w + (regular l z w).card)
    (↑(regular l z w).card:ℂ)
  have h₂ := norm_sub_le (S l z w + correction l z w) (correction l z w)
  rw [add_sub_cancel_right] at h₁ h₂
  linarith only [h₁,h₂,e,hr,hn,hs',mul_le_mul_of_nonneg_right hg hs]

theorem additive (bw : Bombieri) : Additive := by
  intro p _ hp l _ z w h
  linarith [exp_bound bw hp l z w h]

theorem eight (hw : Hasse) (bw : Bombieri) (d : Dusart) (n : ℕ) : Rep 8 n :=
  components (smooth hw) (additive bw) d n

end Pollock.Projective
