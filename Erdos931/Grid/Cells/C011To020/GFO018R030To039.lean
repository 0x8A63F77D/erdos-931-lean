module
public import Erdos931.Grid.Cells.C011To020.GFO018Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018

theorem ray030 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray032 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray033 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray034 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray035 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray036 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray038 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray039 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed030To039 : [
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩,
  ⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray030 ray031) (all_append _ _ _ ray032 (all_append _ _ _ ray033 ray034))) (all_append _ _ _ (all_append _ _ _ ray035 ray036) (all_append _ _ _ ray037 (all_append _ _ _ ray038 ray039))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018.packed030To039
