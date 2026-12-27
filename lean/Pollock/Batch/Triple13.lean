module

public import Pollock.Batch.Triple12
meta import Pollock.StrictBuilder

/-! Positive three-term supports for tile indices 4816 through 5947. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeTriples `Pollock.batch 2097152 2600000000 13500000000 4816 5948)
