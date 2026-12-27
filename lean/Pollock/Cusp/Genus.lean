module

public import Pollock.Cusp.Kernels
public import Mathlib.Data.Nat.Factorization.Induction

/-! From local integral isometries at prime powers to the arbitrary
    modulus in a theta transformation. In particular 2 is never inverted. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

structure Genus (q : Integral) : Prop where
  positive : q.Positive
  isometry : ∀ p k : ℕ, p.Prime → Equivalent q (p^k)

theorem main_genus : Genus mainForm :=
  ⟨main_positive,fun _ _ _ => ⟨AddEquiv.refl _,fun _ => rfl⟩⟩

variable {a b : ℕ} {q : Integral}

def paired (h : a.Coprime b) : Residues (a*b) ≃+ Residues a × Residues b where
  toFun x := (fun i => (ZMod.chineseRemainder h (x i)).1,
              fun i => (ZMod.chineseRemainder h (x i)).2)
  invFun y := fun i => (ZMod.chineseRemainder h).symm (y.1 i, y.2 i)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp; exact ⟨rfl,rfl⟩

theorem paired_eval (h : a.Coprime b) (q : Integral) (x : Residues (a*b)) :
    ZMod.chineseRemainder h (q.eval x) =
      (q.eval (paired h x).1,q.eval (paired h x).2) := by
  apply Prod.ext <;> simp [Integral.eval,paired]

theorem combine (h : a.Coprime b) (ha : Equivalent q a) (hb : Equivalent q b) :
    Equivalent q (a*b) := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨f,hf⟩ := hb
  let r := paired h
  refine ⟨(r.trans (e.prodCongr f)).trans r.symm,fun x => ?_⟩
  apply (ZMod.chineseRemainder h).injective
  rw [paired_eval,paired_eval]
  change (q.eval (r (r.symm (e (r x).1,f (r x).2))).1,
          q.eval (r (r.symm (e (r x).1,f (r x).2))).2) = _
  rw [r.apply_symm_apply,he,hf]

theorem Genus.equivalent (g : Genus q) (c : ℕ) [NeZero c] : Equivalent q c := by
  refine Nat.recOnPrimeCoprime (motive := fun n => n ≠ 0 → Equivalent q n)
    (fun h => (h rfl).elim) (fun p k hp _ => g.isometry p k hp)
    (fun a b ha hb h x y _ => combine h (x (by omega)) (y (by omega))) c (NeZero.ne c)

end Pollock.Waibel
