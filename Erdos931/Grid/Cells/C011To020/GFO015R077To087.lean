module
public import Erdos931.Grid.Cells.C011To020.GFO015Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015

theorem ray077 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray078 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray079 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray080 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray081 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray082 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray083 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray084 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray085 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray086 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray087 : [⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed077To087 : [
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,2,0⟩,
  ⟨1,1,5,0,0⟩,
  ⟨1,1,5,0,1⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray077 ray078) (all_append _ _ _ ray079 (all_append _ _ _ ray080 ray081))) (all_append _ _ _ (all_append _ _ _ ray082 (all_append _ _ _ ray083 ray084)) (all_append _ _ _ ray085 (all_append _ _ _ ray086 ray087))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015.packed077To087
