module
public import Erdos931.Grid.Cells.C021To030.GFO027Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027

theorem ray096 : [⟨1,2,1,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray097 : [⟨1,2,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray098 : [⟨1,2,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray099 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray100 : [⟨1,2,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray101 : [⟨1,2,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray102 : [⟨1,2,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray103 : [⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed096To103 : [
  ⟨1,2,1,0,3⟩,
  ⟨1,2,1,1,0⟩,
  ⟨1,2,1,1,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,2,2,0,1⟩,
  ⟨1,2,2,0,2⟩,
  ⟨1,2,2,1,0⟩,
  ⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray096 ray097) (all_append _ _ _ ray098 ray099)) (all_append _ _ _ (all_append _ _ _ ray100 ray101) (all_append _ _ _ ray102 ray103)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027.packed096To103
