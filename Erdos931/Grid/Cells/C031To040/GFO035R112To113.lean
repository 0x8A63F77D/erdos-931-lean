module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray112 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray113 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed112To113 : [
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray112 ray113)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed112To113
