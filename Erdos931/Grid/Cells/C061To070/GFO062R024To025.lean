module
public import Erdos931.Grid.Cells.C061To070.GFO062Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO062

theorem ray024 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed024To025 : [
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray024 ray025)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO062
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO062.packed024To025
