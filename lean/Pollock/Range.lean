module

public import Pollock.Hundred
public import Pollock.Words

/-! The larger C++ word tests are external to the Lean kernel. The
    basic and kernel-only finite theorems use no such hypotheses. -/
@[expose] public section
namespace Pollock

def B₄ : ℕ := 100000000000000
def B₇ : ℕ := 185663897915887419770187330982843479761424498

theorem four_large (h : Words.PositivePassed 65285684 B₄) :
    Strict.Range 4 65285684 B₄ := Words.strict_sound h

theorem large_interval (h : Words.PositivePassed 65285684 B₄) :
    Strict.Range 7 251 B₇ :=
  Strict.positive_seven (i := 7071066) (j := 10855924171) (l := 653039685519817) (four_large h)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem large_exact (h : Words.PositivePassed 65285684 B₄)
    (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ B₇) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions :=
  Strict.characterize (large_interval h) n lo hi

theorem theorem3 (h : Words.PositivePassed 65285684 B₄) (n : ℕ) (_lo : 1 ≤ n) (hi : n ≤ B₇) :
    ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) :=
  Strict.at_most (large_interval h) n hi

theorem padded_control (h : Words.Passed 100000001 30000000000000) :
    Covers 7 0 3191607689667755471165029375291097545440151 :=
  seven_up_to (i := 3872979) (j := 4400552981) (k := 168538938360591)
    (glue four_hundred (Words.sound h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem theorem3_basic (n : ℕ) (_lo : 1 ≤ n) (hi : n ≤ 29411936678556244965131) :
    ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) :=
  (rep_iff 7 n).mp (seven_kernel n (Nat.zero_le _) hi)

end Pollock
