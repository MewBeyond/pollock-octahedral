module

public import Pollock.Strict
meta import Pollock.StrictBuilder

/-! The initial positive one- and two-term supports for the extended proof. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makePair `Pollock.batch 2097152 600000000 2600000000)
