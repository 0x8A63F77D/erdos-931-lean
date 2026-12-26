module
public import Erdos931.Grid.Cells.C031To040.GFO031Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO031

theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed022To023 : [
  ⟨1,2,1,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray022 ray023)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO031
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO031.packed022To023
