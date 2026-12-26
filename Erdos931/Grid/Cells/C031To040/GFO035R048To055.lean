module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray048 : [⟨1,1,1,5,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray049 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray050 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray051 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray052 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray053 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray054 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray055 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed048To055 : [
  ⟨1,1,1,5,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray048 ray049) (all_append _ _ _ ray050 ray051)) (all_append _ _ _ (all_append _ _ _ ray052 ray053) (all_append _ _ _ ray054 ray055)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed048To055
