module
public import Erdos931.Grid.Cells.C021To030.GFO026Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026

theorem ray060 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray061 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray062 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray063 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray064 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray065 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed060To065 : [
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray060 (all_append _ _ _ ray061 ray062)) (all_append _ _ _ ray063 (all_append _ _ _ ray064 ray065)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026.packed060To065
