module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray088 : [⟨1,2,0,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray089 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray090 : [⟨1,2,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray091 : [⟨1,2,0,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray092 : [⟨1,2,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray093 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray094 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray095 : [⟨1,2,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed088To095 : [
  ⟨1,2,0,0,4⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,0,1,1⟩,
  ⟨1,2,0,1,2⟩,
  ⟨1,2,0,2,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,1,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray088 ray089) (all_append _ _ _ ray090 ray091)) (all_append _ _ _ (all_append _ _ _ ray092 ray093) (all_append _ _ _ ray094 ray095)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed088To095
