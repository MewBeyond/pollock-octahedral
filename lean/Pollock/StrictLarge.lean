module

public import Pollock.Strict
meta import Pollock.StrictBuilder

/-! Positive four-term certificate. The first three bounds are exclusive
    endpoints of pruned source tables. The last two are inclusive. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.certify
  `Pollock.positiveTiles `Pollock.strictFour
  4194304 100000000 480000000 2400000000 65285684 10000000000)
