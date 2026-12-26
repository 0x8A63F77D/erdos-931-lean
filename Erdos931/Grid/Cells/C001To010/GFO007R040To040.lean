module
public import Erdos931.Grid.Cells.C001To010.GFO007Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO007

theorem ray040 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed040To040 : [
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := ray040
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO007
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO007.packed040To040
