module
public import Erdos931.Grid.Cells.C001To010.GFO001Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

theorem ray117 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray118 : [⟨2,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray119 : [⟨2,1,0,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray120 : [⟨2,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray121 : [⟨2,1,0,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray122 : [⟨2,1,0,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray123 : [⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray124 : [⟨2,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray125 : [⟨2,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed117To125 : [
  ⟨2,1,0,1,0⟩,
  ⟨2,1,0,1,1⟩,
  ⟨2,1,0,1,2⟩,
  ⟨2,1,0,2,0⟩,
  ⟨2,1,0,2,1⟩,
  ⟨2,1,0,3,0⟩,
  ⟨2,1,1,0,0⟩,
  ⟨2,1,1,0,1⟩,
  ⟨2,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray117 ray118) (all_append _ _ _ ray119 ray120)) (all_append _ _ _ (all_append _ _ _ ray121 ray122) (all_append _ _ _ ray123 (all_append _ _ _ ray124 ray125))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.packed117To125
