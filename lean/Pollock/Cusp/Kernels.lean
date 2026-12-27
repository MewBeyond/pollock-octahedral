module

public import Pollock.Cusp.Packing
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The quadratic kernel, including even denominators and every integral
    form equivalent to the given one modulo the cusp denominator. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open ZMod
variable {c : ℕ} [NeZero c]

def ordinary (c : ℕ) [NeZero c] : Character (ZMod c) where
  e := stdAddChar
  unit x := by rw [stdAddChar_apply,Circle.norm_coe]
  plus := AddChar.map_add_eq_mul _
  minus x y := by
    rw [AddChar.map_sub_eq_div,div_eq_mul_inv,
      Complex.inv_eq_conj (z := stdAddChar y) (by rw [stdAddChar_apply,Circle.norm_coe])]
  faithful x h e := h (injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))

abbrev Fiber (c r : ℕ) := {x : ZMod c // (r:ZMod c)*x = 0}

theorem fiber_card (c r : ℕ) [NeZero c] : Nat.card (Fiber c r) = c.gcd r := by
  let e : Fiber c r ≃ (nsmulAddMonoidHom r : ZMod c →+ ZMod c).ker :=
    Equiv.subtypeEquivRight fun a => by
      rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,nsmul_eq_mul]
  rw [Nat.card_congr e,IsAddCyclic.card_nsmulAddMonoidHom_ker,Nat.card_eq_fintype_card,ZMod.card]

def nullspace (c : ℕ) [NeZero c] : Finset (Triple (ZMod c)) :=
  {x | 30*x 0 = 0 ∧ 38*x 1 = 0 ∧ 52*x 2 = 0}

theorem in_nullspace (x : Triple (ZMod c)) :
    x ∈ nullspace c ↔ 30*x 0 = 0 ∧ 38*x 1 = 0 ∧ 52*x 2 = 0 := by simp [nullspace]

def diagonalKernel (c : ℕ) [NeZero c] :
    ↥(nullspace c) ≃ (Fiber c 30 × Fiber c 38) × Fiber c 52 where
  toFun x := by
    obtain ⟨a,b,d⟩ := (in_nullspace x.val).mp x.property
    exact ((⟨x.val 0,by simpa using a⟩,⟨x.val 1,by simpa using b⟩),⟨x.val 2,by simpa using d⟩)
  invFun x := ⟨![x.1.1.val,x.1.2.val,x.2.val],(in_nullspace _).mpr (by
    simpa using And.intro x.1.1.property (And.intro x.1.2.property x.2.property))⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv x := by rfl

theorem kernel_size (c : ℕ) [NeZero c] : (nullspace c).card = radical c := by
  have h := Nat.card_congr (diagonalKernel c)
  rw [Nat.card_prod,Nat.card_prod,fiber_card,fiber_card,fiber_card,
    Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h

theorem radical_level (c : ℕ) : radical c = radical (c.gcd 29640) := by
  simp only [radical,Nat.gcd_assoc]
  rw [Nat.gcd_eq_right (by decide : 30 ∣ 29640),Nat.gcd_eq_right (by decide : 38 ∣ 29640),
    Nat.gcd_eq_right (by decide : 52 ∣ 29640)]

abbrev Residues (c : ℕ) := Triple (ZMod c)

def polar (a : ZMod c) (w t : Residues c) :=
  a*(30*w 0*t 0+38*w 1*t 1+52*w 2*t 2)

theorem detectable {a : ZMod c} (ha : IsUnit a) (w : Residues c) (hw : w ∉ nullspace c) :
    ∃ t, polar a w t ≠ 0 := by
  by_contra! h
  apply hw
  apply (in_nullspace _).mpr
  have step (t : Residues c) : 30*w 0*t 0+38*w 1*t 1+52*w 2*t 2 = 0 :=
    ha.mul_left_cancel ((h t).trans (mul_zero _).symm)
  exact ⟨by simpa using step ![1,0,0],by simpa using step ![0,1,0],by simpa using step ![0,0,1]⟩

def Integral.gauss (q : Integral) (a : ZMod c) (L : Residues c →+ ZMod c) :=
  ∑ x : Residues c, stdAddChar (a*q.eval x+L x)

theorem diagonal_bound {a : ZMod c} (ha : IsUnit a) (L : Residues c →+ ZMod c) :
    ‖mainForm.gauss a L‖ ^ 2 ≤ (radical c:ℝ)*(c:ℝ)^3 := by
  have e := gauss_bound (ordinary c) (fun x => a*mainForm.eval x+L x) (polar a) (by
    intro w x t
    simp [Integral.eval,mainForm,Pi.add_apply,polar]
    ring) (nullspace c) (detectable ha)
  rw [kernel_size,show Fintype.card (Residues c) = c^3 by
    unfold Residues Triple
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin],Nat.cast_pow] at e
  exact e

def Equivalent (q : Integral) (c : ℕ) : Prop :=
  ∃ e : Residues c ≃+ Residues c, ∀ x, q.eval (e x) = mainForm.eval x

theorem genus_sum {q : Integral} (h : Equivalent q c) (a : ZMod c)
    (L : Residues c →+ ZMod c) :
    ∃ J : Residues c →+ ZMod c, q.gauss a L = mainForm.gauss a J ∧ (L = 0 → J = 0) := by
  obtain ⟨e,he⟩ := h
  refine ⟨L.comp e.toAddMonoidHom,?_,by intro eq; subst L; rfl⟩
  unfold Integral.gauss
  rw [← e.toEquiv.sum_comp (fun x => stdAddChar (a*q.eval x+L x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change stdAddChar (a*q.eval (e x)+L (e x)) = stdAddChar (a*mainForm.eval x+L (e x))
  rw [he]

theorem genus_constant {q : Integral} (h : Equivalent q c) (a : ZMod c) :
    q.gauss a 0 = mainForm.gauss a 0 := by
  obtain ⟨J,he,hJ⟩ := genus_sum h a 0
  rw [he,hJ rfl]

theorem genus_multiplier {q : Integral} (h : Equivalent q c) {a : ZMod c} (ha : IsUnit a)
    (L : Residues c →+ ZMod c) :
    ‖q.gauss a L‖ / (Real.sqrt ((c:ℝ)^3) * Real.sqrt 59280) ≤
      Real.sqrt ((radical (c.gcd 29640):ℝ)/59280) := by
  rw [← radical_level]
  have hc := NeZero.pos c
  apply multiplier (by positivity) (by norm_num)
  obtain ⟨J,e,_⟩ := genus_sum h a L
  rw [e]
  exact diagonal_bound ha _

end Pollock.Waibel
