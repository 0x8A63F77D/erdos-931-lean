module
public import Erdos931.Grid.Cells.C001To010.GFO004Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004

theorem ray026 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray027 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray028 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray029 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray030 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray032 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray033 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray034 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray035 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray036 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray038 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray039 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray040 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray041 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray042 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed026To042 : [
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray026 ray027) (all_append _ _ _ ray028 ray029)) (all_append _ _ _ (all_append _ _ _ ray030 ray031) (all_append _ _ _ ray032 ray033))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray034 ray035) (all_append _ _ _ ray036 ray037)) (all_append _ _ _ (all_append _ _ _ ray038 ray039) (all_append _ _ _ ray040 (all_append _ _ _ ray041 ray042)))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004.packed026To042
