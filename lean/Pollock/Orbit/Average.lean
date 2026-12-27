module

public import Pollock.Orbit.Evaluation
public import Pollock.HeckeAction

/-! Recover the translated probability space from the initial toric
    atoms, class representatives and the degree-p eigenvalue equations. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Finset Pollock.Lattice

variable {d m s N : ℕ} {μ : Fin (d+1) → ℝ} {f : Fin d → ℝ}

attribute [local instance] pr

structure Placement (ξ : V ℤ) (c : ℕ) where
  torus : Fin c → Action
  inside : ∀ a, Centralizer.Inside (torus a) ξ
  finite : ∀ a, Action.Restricted (torus a)

structure Average (F : Frame μ f) (P h : Fin d → ℝ) (N : ℕ) (v : Valid m s)
    (T : ∀ i, HeckeAction s (h i)) where
  X : Chart v d
  count : ℕ
  chart : Placement (initial N) count
  weight : Fin count → ℝ
  pos : ∀ a, 0 < weight a
  total : ∑ a, weight a = 1
  period : ∀ i : Fin d, ∑ a, weight a *
    F.U (X.label (chart.torus a*Alignment.align (initial N) m)) i.succ = P i
  degree : ∀ (i : Fin d) (p : ↥s.primeFactors),
    X.Equation (Bundle.data v p) (fun k => (F.U k i.succ:ℂ))
      (firstEigen p.val ((T i).alpha p.val))

namespace Average
variable {F : Frame μ f} {P h : Fin d → ℝ} {v : Valid m s}
    {T : ∀ i, HeckeAction s (h i)} (A : Average F P h N v T)

def start (a : Fin A.count) := A.chart.torus a*Alignment.align (initial N) m

def loc (a : Fin A.count) := A.X.label (A.start a)

def after (a : Fin A.count) (j : Translations s) := A.X.label (A.start a*move v j)

theorem allowed (a : Fin A.count) : Action.Restricted (A.start a) :=
  (A.chart.finite a).mul (Action.aligned _ v.level)

theorem afterClass (a : Fin A.count) (j : Translations s) :
    A.X.C.same (A.start a*move v j) (A.X.rep (A.after a j)) :=
  A.X.realizes ((A.allowed a).mul (Action.translation _ _))

def localValues (a : Fin A.count) (i : Fin d) :
    Eigen s (fun p => firstEigen p ((T i).alpha p)) (F.U (A.loc a) i.succ:ℂ)
      (fun j => (F.U (A.after a j) i.succ:ℂ)) :=
  A.X.eigen (fun k => (F.U k i.succ:ℂ)) (A.start a) (A.allowed a) _ (A.degree i)

theorem normalization (T : ∀ i : Fin d, HeckeAction s (h i)) (i : Fin d) :
    ∏ p ∈ s.primeFactors, (T i).T p (s.factorization p) =
    (Fintype.card (Translations s):ℂ)*(h i:ℂ) := by
  have ne : (Fintype.card (Translations s):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Translations.card_pos s).ne'
  rw [(T i).action,prod_div_distrib,← Nat.cast_prod,← Translations.count,
    mul_div_cancel₀ _ ne]

theorem eigen (a : Fin A.count) (i : Fin d) :
    ∑ j, (F.U (A.after a j) i.succ:ℂ) =
    (∏ p ∈ s.primeFactors, (T i).T p (s.factorization p))*(F.U (A.loc a) i.succ:ℂ) :=
  (A.localValues a i).evaluate

theorem eigen_real (a : Fin A.count) (i : Fin d) :
    ∑ j, F.U (A.after a j) i.succ =
    Fintype.card (Translations s) * h i * F.U (A.loc a) i.succ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,A.eigen,normalization]
  push_cast
  rfl

abbrev IndexSet := Fin A.count × Translations s

def probability (b : A.IndexSet) : ℝ :=
  A.weight b.1 / Fintype.card (Translations s)

theorem prob_pos (b : A.IndexSet) : 0 < A.probability b :=
  div_pos (A.pos _) (Nat.cast_pos.mpr (Translations.card_pos s))

theorem prob_total : ∑ b, A.probability b = 1 := by
  have ne : (Fintype.card (Translations s):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Translations.card_pos s).ne'
  rw [Fintype.sum_prod_type]
  simp only [probability,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ ne,A.total]

theorem moment (i : Fin d) :
    ∑ b : A.IndexSet, A.probability b * F.U (A.after b.1 b.2) i.succ = P i * h i := by
  have ne : (Fintype.card (Translations s):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Translations.card_pos s).ne'
  have e : ∑ a, A.weight a * F.U (A.loc a) i.succ = P i := A.period i
  rw [Fintype.sum_prod_type,← e,sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [probability,← mul_sum,A.eigen_real]
  field_simp

theorem vector (hn : 0 < N) (hd : m ∣ N) (b : A.IndexSet) (hb : A.after b.1 b.2=0)
    (seed : Seed N) : FromVector (initial N) m s := by
  have e := A.afterClass b.1 b.2
  rw [hb,A.X.origin] at e
  exact recover A.X.C v (Centralizer.fixes (A.chart.inside b.1))
    (Alignment.aligned v.level hd hn (initial_norm seed)) b.2 e

def samples (hn : 0 < N) (hd : m ∣ N) : Samples F P h N m s :=
  let e := (Fintype.equivFin A.IndexSet).symm
  { count := Fintype.card A.IndexSet
    loc := fun k => A.after (e k).1 (e k).2
    weight := fun k => A.probability (e k)
    pos := fun k => A.prob_pos (e k)
    total := (e.sum_comp A.probability).trans A.prob_total
    average := fun i => (e.sum_comp (fun b => A.probability b *
      F.U (A.after b.1 b.2) i.succ)).trans (A.moment i)
    lift := fun k => A.vector hn hd (e k) }

end Average
end Pollock.Orbit
