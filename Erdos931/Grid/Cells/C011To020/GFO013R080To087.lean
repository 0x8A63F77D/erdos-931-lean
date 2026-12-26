module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray080 : [⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray081 : [⟨1,1,2,3,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray082 : [⟨1,1,2,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray083 : [⟨1,1,2,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray084 : [⟨1,1,2,5,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray085 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray086 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray087 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed080To087 : [
  ⟨1,1,2,3,1⟩,
  ⟨1,1,2,3,2⟩,
  ⟨1,1,2,4,0⟩,
  ⟨1,1,2,4,1⟩,
  ⟨1,1,2,5,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray080 (all_append _ _ _ ray081 (all_append _ _ _ ray082 (all_append _ _ _ ray083 (all_append _ _ _ ray084 (all_append _ _ _ ray085 (all_append _ _ _ ray086 ray087)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed080To087
