module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray088 : [⟨1,1,3,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray089 : [⟨1,1,3,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray090 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray091 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray092 : [⟨1,1,3,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray093 : [⟨1,1,3,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray094 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray095 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed088To095 : [
  ⟨1,1,3,0,3⟩,
  ⟨1,1,3,0,4⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩,
  ⟨1,1,3,1,2⟩,
  ⟨1,1,3,1,3⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray088 (all_append _ _ _ ray089 (all_append _ _ _ ray090 (all_append _ _ _ ray091 (all_append _ _ _ ray092 (all_append _ _ _ ray093 (all_append _ _ _ ray094 ray095)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed088To095
