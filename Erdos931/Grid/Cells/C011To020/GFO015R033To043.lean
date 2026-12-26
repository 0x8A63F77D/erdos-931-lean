module
public import Erdos931.Grid.Cells.C011To020.GFO015Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015

theorem ray033 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray034 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray035 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray036 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray038 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray039 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray040 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray041 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray042 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray043 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed033To043 : [
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray033 ray034) (all_append _ _ _ ray035 (all_append _ _ _ ray036 ray037))) (all_append _ _ _ (all_append _ _ _ ray038 (all_append _ _ _ ray039 ray040)) (all_append _ _ _ ray041 (all_append _ _ _ ray042 ray043))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015.packed033To043
