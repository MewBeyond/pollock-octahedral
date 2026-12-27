module

public import Pollock.Companion.Board

/-! Correctness of the projection of possible failures. A bit can disappear
    only after the tests have yielded a tree for that state. -/
@[expose] public section
namespace Pollock.Companion

def Keeps (pool : List Triple) (Y Z side A a b c n m l : ℕ) (start left : Set Five) : Prop :=
  ∀ F ∈ start, F ∉ left → Tree pool Y Z side A F a b c n m l

variable {Y Z side A a b c n m l : ℕ} {S T U V : Set Five}

variable {pool : List Triple}

theorem Keeps.budget : Keeps pool Y Z side A a b c n m l S S :=
  fun _ h e => (e h).elim

theorem Keeps.hit (h : ∀ F ∈ S, F ∉ T →
    ∃ t, Hit pool t Y Z side A F a b c n m l) : Keeps pool Y Z side A a b c n m l S T := by
  intro F hf hn
  obtain ⟨t,k⟩ := h F hf hn
  exact Tree.stop t k

theorem Keeps.next (h : Keeps pool Y Z side A a b c n m l S T)
    (k : Keeps pool Y Z side A a b c n m l T U) : Keeps pool Y Z side A a b c n m l S U := by
  intro F hf hu
  by_cases ht : F ∈ T
  · exact k F ht hu
  · exact h F hf ht

theorem Keeps.rotate (h : Keeps pool Y Z side A b c a m l n S T) :
    Keeps pool Y Z side A a b c n m l S T :=
  fun F hf ht => Tree.turn (h F hf ht)

theorem Keeps.both (h : Keeps pool Y Z side A a b c n m l S T)
    (k : Keeps pool Y Z side A a b c n m l S U) : Keeps pool Y Z side A a b c n m l S (T ∩ U) := by
  intro F hf e
  by_cases ht : F ∈ T
  · exact k F hf (fun hu => e ⟨ht,hu⟩)
  · exact h F hf ht

theorem Keeps.branch (f : Fin 3 → Set Five)
    (h : ∀ i, Keeps pool Y Z side A (a+3^n*i.val) b c (n+1) m l S (f i)) :
    Keeps pool Y Z side A a b c n m l S (⋃ i, f i) := by
  intro F hf e
  exact Tree.split fun i => h i F hf (fun h' => e (Set.mem_iUnion.mpr ⟨i,h'⟩))

/-- An earlier bad extension need not be tested again at a sibling. -/
theorem Keeps.sequential (p : Fin 3 → Fin 3) (all : Function.Surjective p)
    (x : Keeps pool Y Z side A (a+3^n*(p 0).val) b c (n+1) m l S T)
    (y : Keeps pool Y Z side A (a+3^n*(p 1).val) b c (n+1) m l (S \ T) U)
    (z : Keeps pool Y Z side A (a+3^n*(p 2).val) b c (n+1) m l ((S \ T) \ U) V) :
    Keeps pool Y Z side A a b c n m l S (T ∪ U ∪ V) := by
  intro F hf e
  have et : F ∉ T := fun t => e (Or.inl (Or.inl t))
  have eu : F ∉ U := fun t => e (Or.inl (Or.inr t))
  have ev : F ∉ V := fun t => e (Or.inr t)
  apply Tree.split
  intro i
  obtain ⟨j,rfl⟩ := all i
  fin_cases j
  · exact x F hf et
  · exact y F ⟨hf,et⟩ eu
  · exact z F ⟨⟨hf,et⟩,eu⟩ ev

theorem Keeps.common
    (h : ∀ i j k : Fin 3, Keeps pool Y Z side A
      (a+3^n*i.val) (b+3^m*j.val) (c+3^l*k.val) (n+1) (m+1) (l+1) S T) :
    Keeps pool Y Z side A a b c n m l S T := by
  intro F hf e
  exact Tree.split fun i => Tree.turn (Tree.split fun j =>
    Tree.turn (Tree.split fun k => Tree.turn (h i j k F hf e)))

theorem Keeps.tile (h : Keeps pool Y Z side A 0 1 2 1 1 1 Set.univ ∅) (F : Five) :
    Tile pool A F Y Z side := Tile.covered (h F (Set.mem_univ _) (Set.notMem_empty _))

end Pollock.Companion
