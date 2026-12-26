module
public import Erdos931.Grid.Cells.C041To050.GFO047Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO047

theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed021To023 : [
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray021 (all_append _ _ _ ray022 ray023))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO047
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO047.packed021To023
