module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray128 : [⟨1,2,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray129 : [⟨1,2,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray130 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray131 : [⟨1,2,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray132 : [⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray133 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray134 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray135 : [⟨2,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed128To135 : [
  ⟨1,2,1,0,2⟩,
  ⟨1,2,1,1,0⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,2,2,0,1⟩,
  ⟨1,2,3,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray128 (all_append _ _ _ ray129 (all_append _ _ _ ray130 (all_append _ _ _ ray131 (all_append _ _ _ ray132 (all_append _ _ _ ray133 (all_append _ _ _ ray134 ray135)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed128To135
