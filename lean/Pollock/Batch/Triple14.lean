module

public import Pollock.Batch.Triple13
meta import Pollock.StrictBuilder

/-! Positive three-term supports for tile indices 5948 through 6437. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeTriples `Pollock.batch 2097152 2600000000 13500000000 5948 6438)
