module

public import Pollock.Edges.Coordinates

/-! Split the incidence set first by norm and trace, then independently
    choose coordinates and eigenlines. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Pollock.Even Pollock.Even.Based

variable {A : ℕ} (D : Base)

abbrev Sheet (A : ℕ) := Σ q : {q // admissible A q}, Compatible D q.val A

abbrev Page (A k : ℕ) (t : ℤ) := Σ q : Core k t, Compatible D q.val A

abbrev Book (A : ℕ) := Σ i : Tag A, Page D A (tag i).1 (tag i).2

theorem admits {k : ℕ} {t : ℤ} (h : k ∣ 2*A ∧ k ∣ t.natAbs) (q : Core k t) :
    admissible A q.val := by
  simpa only [admissible,q.property.1,q.property.2] using h

def join (b : Book D A) : Sheet D A :=
  ⟨⟨b.2.1.val,admits (allowed b.1) b.2.1⟩,b.2.2⟩

theorem join_inj : Function.Injective (join D (A := A)) := by
  rintro ⟨i,⟨x,hx,ex⟩,u⟩ ⟨j,⟨y,hy,ey⟩,v⟩ h
  have p : x = y := congrArg (fun z => z.1.val) h
  subst y
  have e : i = j := distinct (Prod.ext (hx.symm.trans hy) (ex.symm.trans ey))
  subst j
  have hu : u.val = v.val := congrArg (fun z => z.2.val) h
  obtain rfl := Subtype.ext hu
  rfl

theorem join_surj (ha : A ∣ 3705) : Function.Surjective (join D (A := A)) := by
  rintro ⟨⟨x,h⟩,u⟩
  obtain ⟨i,k⟩ := cover_tags ha h
  exact ⟨⟨i,⟨x,by rw [k];exact ⟨rfl,rfl⟩⟩,u⟩,rfl⟩

def partition (ha : A ∣ 3705) : Sheet D A ≃ Book D A :=
  (Equiv.ofBijective (join D) ⟨join_inj D,join_surj D ha⟩).symm

def ordinary (ha : A ∣ 3705) {k m : ℕ} {d t : ℤ} (s : Slice k t m d)
    (h : k ∣ 2*A ∧ k ∣ t.natAbs) {u : ℕ} (ht : t.natAbs = u) (e : ¬(k = 1 ∧ u = 2)) :
    Page D A k t ≃ Pts m × Fixed A k u := by
  have f (q : Core k t) : ¬trivial q.val := by
    simp only [trivial,q.property.1,q.property.2,ht,e,not_false_eq_true]
  let z (q : Core k t) : Compatible D q.val A ≃ Fixed A k u := by
    have a := fixedLabels D ha (admits h q) (f q)
    rw [q.property.1,q.property.2,ht] at a
    exact a
  exact (Equiv.sigmaCongr s.coords z).trans (Equiv.sigmaEquivProd _ _)

theorem point_zero (v : Pts 0) : v.val = (0,0,0) := by
  have a := vector_zero v.val (by simpa using (sphere_mem _ _).mp v.property)
  exact Prod.ext a.1 (Prod.ext a.2.1 a.2.2)

def omit_zero (T : Type) : Pts 0 × T ≃ T where
  toFun := Prod.snd
  invFun y := (⟨(0,0,0),(sphere_mem _ _).mpr (by decide)⟩,y)
  left_inv u := Prod.ext (Subtype.ext (point_zero u.1).symm) rfl
  right_inv _ := rfl

def special (s : Fin 2) : Page D A 1 (2*sgn s) ≃ Tuples A := by
  have h (q : Core 1 (2*sgn s)) : trivial q.val := by
    refine ⟨q.property.1,?_⟩
    rw [q.property.2]
    fin_cases s <;> decide
  exact (Equiv.sigmaCongr (oSlice s).coords fun q =>
    identityLabels (A := A) D (h q)).trans <|
    (Equiv.sigmaEquivProd _ _).trans (omit_zero _)

abbrev Content : Tag A → Type
  | .one _ => Stabilizer.Directions A 1
  | .third _ => Pts 3 × Fixed A 1 1
  | .fourth _ => Pts 1 × Fixed A 2 2
  | .sixth _ _ => Pts 3 × Fixed A 3 3
  | .pure k => Pure A k.val
  | .even k => Pure A (2*k.val)

def pages (ha : A ∣ 3705) (labels : Tuples A ≃ Stabilizer.Directions A 1)
    (i : Tag A) : Page D A (tag i).1 (tag i).2 ≃ Content i := by
  have w := allowed i
  cases i with
  | one s => exact (special D s).trans labels
  | third s => exact ordinary D ha (tSlice s) w (u := 1) (by fin_cases s <;> decide) (by decide)
  | fourth s => exact ordinary D ha (fSlice s) w (u := 2) (by fin_cases s <;> decide) (by decide)
  | sixth s j => exact ordinary D ha (sSlice s) w (u := 3) (by fin_cases s <;> decide) (by decide)
  | pure k => exact ordinary D ha (aSlice k.val) w (u := 0) rfl (by simp)
  | even k => exact ordinary D ha (aSlice (2*k.val)) w (u := 0) rfl (by simp)

end Pollock.Edges
