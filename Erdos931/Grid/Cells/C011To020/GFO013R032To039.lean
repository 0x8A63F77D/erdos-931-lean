module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray032 : [⟨1,1,0,5,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray033 : [⟨1,1,0,6,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray034 : [⟨1,1,0,6,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray035 : [⟨1,1,0,7,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray036 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray038 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray039 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed032To039 : [
  ⟨1,1,0,5,2⟩,
  ⟨1,1,0,6,0⟩,
  ⟨1,1,0,6,1⟩,
  ⟨1,1,0,7,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray032 (all_append _ _ _ ray033 (all_append _ _ _ ray034 (all_append _ _ _ ray035 (all_append _ _ _ ray036 (all_append _ _ _ ray037 (all_append _ _ _ ray038 ray039)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed032To039
