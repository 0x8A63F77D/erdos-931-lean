module
public import Erdos931.Grid.Cells.C001To010.GFO010Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO010

theorem ray031 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed031To031 : [
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := ray031
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO010
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO010.packed031To031
