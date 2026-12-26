module
public import Erdos931.Grid.Cells.C011To020.GFO016Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016

theorem ray036 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray038 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray039 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray040 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray041 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray042 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray043 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray044 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed036To044 : [
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray036 ray037) (all_append _ _ _ ray038 ray039)) (all_append _ _ _ (all_append _ _ _ ray040 ray041) (all_append _ _ _ ray042 (all_append _ _ _ ray043 ray044))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016.packed036To044
