module

public import Pollock.StrictLarge
public import Pollock.StrictSmall

/-! The larger closed seven-term theorem. Its computational proof uses no
    external transcript. The range statement for seven positive terms is
    sharp at the left endpoint. -/
@[expose] public section
namespace Pollock

def kernelLimit : ℕ := 5743135375240498142992904298156

theorem kernel_positive : Strict.Range 7 251 kernelLimit :=
  Strict.positive_seven (i := 70479) (j := 10802847) (l := 20499665322) strictFour
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem kernel_exact (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ kernelLimit) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions :=
  Strict.characterize kernel_positive n hn hu

theorem theorem3_kernel (n : ℕ) (_lo : 1 ≤ n) (hi : n ≤ kernelLimit) :
    ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) :=
  Strict.at_most kernel_positive n hi

end Pollock
