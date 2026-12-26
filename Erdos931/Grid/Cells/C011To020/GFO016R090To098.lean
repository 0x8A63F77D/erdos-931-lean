module
public import Erdos931.Grid.Cells.C011To020.GFO016Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016

theorem ray090 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray091 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray092 : [⟨1,2,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray093 : [⟨1,2,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray094 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray095 : [⟨1,2,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray096 : [⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray097 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray098 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed090To098 : [
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,1,0,2⟩,
  ⟨1,2,1,1,0⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,2,2,0,1⟩,
  ⟨1,2,3,0,0⟩,
  ⟨1,3,0,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray090 ray091) (all_append _ _ _ ray092 ray093)) (all_append _ _ _ (all_append _ _ _ ray094 ray095) (all_append _ _ _ ray096 (all_append _ _ _ ray097 ray098))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016.packed090To098
