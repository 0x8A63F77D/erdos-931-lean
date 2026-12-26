module
public import Erdos931.Grid.Cells.C021To030.GFO025Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO025

theorem ray099 : [⟨2,1,0,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray100 : [⟨2,1,0,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray101 : [⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray102 : [⟨2,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray103 : [⟨2,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray104 : [⟨3,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed099To104 : [
  ⟨2,1,0,2,1⟩,
  ⟨2,1,0,3,0⟩,
  ⟨2,1,1,0,0⟩,
  ⟨2,1,1,0,1⟩,
  ⟨2,1,1,1,0⟩,
  ⟨3,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray099 (all_append _ _ _ ray100 ray101)) (all_append _ _ _ ray102 (all_append _ _ _ ray103 ray104)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO025
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO025.packed099To104
