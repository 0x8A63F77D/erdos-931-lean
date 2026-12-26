module
public import Erdos931.Grid.Cells.C121To130.GFO123Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO123

theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed021To022 : [
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray021 ray022)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO123
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO123.packed021To022
