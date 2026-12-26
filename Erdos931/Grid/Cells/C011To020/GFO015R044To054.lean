module
public import Erdos931.Grid.Cells.C011To020.GFO015Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015

theorem ray044 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray045 : [⟨1,1,1,3,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray046 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray047 : [⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray048 : [⟨1,1,1,5,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray049 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray050 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray051 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray052 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray053 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray054 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed044To054 : [
  ⟨1,1,1,3,1⟩,
  ⟨1,1,1,3,2⟩,
  ⟨1,1,1,4,0⟩,
  ⟨1,1,1,4,1⟩,
  ⟨1,1,1,5,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩,
  ⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray044 ray045) (all_append _ _ _ ray046 (all_append _ _ _ ray047 ray048))) (all_append _ _ _ (all_append _ _ _ ray049 (all_append _ _ _ ray050 ray051)) (all_append _ _ _ ray052 (all_append _ _ _ ray053 ray054))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015.packed044To054
