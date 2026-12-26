module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray144 : [⟨2,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray145 : [⟨2,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed144To145 : [
  ⟨2,1,1,0,1⟩,
  ⟨2,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray144 ray145)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed144To145
