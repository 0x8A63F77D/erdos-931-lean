module
public import Erdos931.Grid.Cells.C001To010.GFO001Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

theorem ray126 : [⟨3,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed126To126 : [
  ⟨3,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := ray126
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.packed126To126
