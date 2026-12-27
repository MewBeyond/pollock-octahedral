module

public import Pollock.Moment.Outside
public import Pollock.Moment.Inflation
public import Pollock.Canonical.Visits

/-! The full-level estimate before averaging. The same Hecke trace
    occurs in the Euler coefficients, the neighbour matrices and the
    selected prime-power recurrence. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

variable {F : LFamily} {r b : ℕ} {q : Shape r} [NeZero b]
variable (P : Family F b q)

def firstRoot (i : Fin P.d) (p : ℕ) : ℝ := 2*(P.data i).c p 1

structure Geometry : Prop where
  positions : Nonempty (Canonical.View P.X P.measure)
  degree : ∀ w : Hurwitz.Place, ¬w.p ∣ q.A →
    Canonical.Equations P.X P.measure w (fun i => firstRoot P i w.p)

theorem geometry : Geometry P where
  positions := ⟨Canonical.realization (Orbit.divisor q) P.X P.frame⟩
  degree w n i := P.translations.degree i w.p w.odd n _

theorem Geometry.target {P : Family F b q} (G : Geometry P) : AtTarget P.measure := by
  obtain ⟨u⟩ := G.positions
  exact Paths.at_target (u.target.marking ⟨q.g,by rw [mul_comm,q.level]⟩)

theorem Geometry.bandMatrix {P : Family F b q} (G : Geometry P)
    (_h : q.A = 3705) (p : ℕ) (hp : p ∈ band) :
    Nonempty (Neighbors P.measure p (fun i => firstRoot P i p)) := by
  obtain ⟨a,_,b⟩ := member hp
  have po : p%2 = 1 := b.eq_two_or_odd.resolve_left (by omega)
  let w : Hurwitz.Place := ⟨p,b,po⟩
  have n : ¬w.p ∣ q.A := by
    intro t
    have l : 121 < w.p := a
    rcases Edges.prime_cases (Orbit.divisor q) t with e|e|e|e <;>
      rw [e] at l <;> exact (by decide : ¬ 121 < 19) (l.trans_le (by decide))
  exact ⟨Canonical.neighborMatrix _ _ w (G.degree w n)⟩

theorem Geometry.paths {P : Family F b q} (G : Geometry P)
    (h : q.A = 3705) (p : ℕ) (hp : p = 7 ∨ p = 11 ∨ p = 17) :
    Nonempty (Return P.measure p (fun i => firstRoot P i p)) := by
  obtain ⟨u⟩ := G.positions
  have ha : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩
  have pr : p.Prime := by rcases hp with rfl|rfl|rfl <;> decide
  have po : p%2 = 1 := by rcases hp with rfl|rfl|rfl <;> decide
  have cp : p.Coprime (2*q.A) := by rw [h];rcases hp with rfl|rfl|rfl <;> decide
  let w : Hurwitz.Place := ⟨p,pr,po⟩
  have good : ¬w.p ∣ q.A := by
    change ¬p ∣ q.A
    rw [h]
    rcases hp with rfl|rfl|rfl <;> decide
  let r := u.table w good (G.degree w good)
  exact ⟨Paths.toReturn (u.target.marking ha) (r.fibers ha cp)⟩

abbrev Input (F : LFamily) : Prop := Even.Input F

theorem ordinary_input {F : LFamily} (u : Input F) : Even.Input F := u

def pen (i : Fin P.d) := totalFee (Even.etaCoeff P) (firstRoot P i)

theorem pen_pos (i : Fin P.d) : 0 ≤ pen P i := by
  unfold pen totalFee fee
  exact Finset.sum_nonneg (fun p hp => mul_nonneg (cut hp).1.le (sq_nonneg _))

variable {K : Kernels}

theorem avg (data : Geometry P) (e : Formula K P) (ha : q.A = 3705) :
    (∑ i, P.value i^2 * Real.exp (-pen P i)) ≤ 51 := by
  apply average _ (full_row P.measure data.target ha).le
  · intro p hp
    obtain ⟨u,_,v⟩ := member hp
    have i : Fin P.d := ⟨0,by rw [full_dimension ha P.measure]; decide⟩
    simpa only [pow_one] using (e.roots i).roots.eta p (by omega) v 1 (by decide)
  · intro i p hp
    obtain ⟨u,_,v⟩ := member hp
    exact (e.roots i).roots.bound p (by omega) v 1 (by decide)
  · intro p hp
    obtain ⟨N⟩ := data.bandMatrix ha p hp
    exact N.nonnegative

theorem max_level (e : Formula K P) (g : SquarefreeGRH F) (ha : q.A = 3705)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (i : Fin P.d) (hp : P.period i ≠ 0) :
    Real.log (P.period i^2) + pen P i + Real.log (ratioSq q.s) + Real.log (69*23) ≤
      0.29 + charge q.s := by
  have hw := e.accumulate g i hp band (fee (Even.etaCoeff P) (firstRoot P i)) subset
    (disjoint q.A) (fun _ t => paid K (e.roots i).roots t)
  have he : weighted q.A (-0.017) 0.289 0.473 0.548 = 1.293 := by
    rw [ha]
    norm_num [weighted,flag]
  rw [he] at hw
  have hl := floor_log q h hm
  have ht : 8.21 ≤ L q.A := by
    rw [ha]
    have a := lowLog (x := 3705) (y := 1) (k := 821) (n := 100)
      (by decide) (by decide) (by decide +kernel)
    norm_num at a
    linarith
  have hu : L q.A ≤ 8.22 := by
    rw [ha]
    have a := highLog (x := 3705) (y := 1) (k := 822) (n := 100)
      (by decide) (by decide) (by decide +kernel)
    norm_num at a
    linarith
  have hn : Real.log (69*23) ≤ 7.37 := by
    have a := highLog (x := 69*23) (y := 1) (k := 737) (n := 100)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at a ⊢
    linarith
  rw [ratio_log q.sp]
  unfold pen totalFee
  linarith only [hw,hl,ht,hu,hn,budget q ha,Lnonneg q.sp]

theorem ratio_pos {s : ℕ} : 0 < ratioSq s :=
  prod_pos fun _ hp => primeRatio_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem exponential (e : Formula K P) (g : SquarefreeGRH F) (ha : q.A = 3705)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (i : Fin P.d) :
    (69*23)*(P.period i^2 * ratioSq q.s) ≤
      Real.exp (0.29+charge q.s)*Real.exp (-pen P i) := by
  by_cases hp : P.period i = 0
  · rw [hp]
    simp
    positivity
  rw [← Real.exp_add, ← Real.log_le_log_iff
    (mul_pos (by norm_num) (mul_pos (by positivity) ratio_pos)) (by positivity),
    Real.log_exp,Real.log_mul (by norm_num : (69:ℝ)*23 ≠ 0)
      (mul_ne_zero (pow_ne_zero _ hp) ratio_pos.ne'),
    Real.log_mul (pow_ne_zero _ hp) ratio_pos.ne']
  linarith only [max_level P e g ha h hm i hp]

end Pollock.Moment
