module
public import Erdos931.Grid.Cells.C011To020.GFO019Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019

theorem ray110 : [⟨1,3,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray111 : [⟨1,3,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray112 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray113 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed110To113 : [
  ⟨1,3,1,0,1⟩,
  ⟨1,3,2,0,0⟩,
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray110 ray111) (all_append _ _ _ ray112 ray113))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019.packed110To113
