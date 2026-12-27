module

public import Pollock.Blocks
public import Pollock.Extension
meta import Pollock.BlockBuilder

/-! Exact gap counts, last exceptions and intervals to one hundred million. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.BlockBuilder.certify
  `Pollock.tables 5 531 24 100000000 #[
    (`Pollock.row3,3,99999998,83873999),
    (`Pollock.row4,4,65285683,46431),
    (`Pollock.row5,5,11579,180)])

@[expose] public section
namespace Pollock

theorem four_hundred : Covers 4 65285684 100000000 := row4.2.2

theorem five_hundred : Covers 5 11580 100000000 := row5.2.2

theorem raw_finite : Covers 8 65285684 1188910550135063535623538391963875 := by
  have h₁ := greedy four_hundred 4166 (by decide)
  have h₂ := greedy h₁ 155301 (by decide)
  have h₃ := greedy h₂ 35334988 (by decide)
  exact greedy h₃ 121268167048 (by decide)

theorem seven_kernel : Covers 7 0 29411936678556244965131 :=
  seven_up_to (i := 4166) (j := 155301) (k := 35334988) four_hundred
    (by decide) (by decide) (by decide)

end Pollock
