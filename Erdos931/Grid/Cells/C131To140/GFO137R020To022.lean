module
public import Erdos931.Grid.Cells.C131To140.GFO137Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO137

theorem ray020 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed020To022 : [
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray020 (all_append _ _ _ ray021 ray022))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO137
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO137.packed020To022
