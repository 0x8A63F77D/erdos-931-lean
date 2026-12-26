module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray120 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray121 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray122 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray123 : [⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray124 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray125 : [⟨1,2,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray126 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray127 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed120To127 : [
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,0,3⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,0,1,1⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray120 (all_append _ _ _ ray121 (all_append _ _ _ ray122 (all_append _ _ _ ray123 (all_append _ _ _ ray124 (all_append _ _ _ ray125 (all_append _ _ _ ray126 ray127)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed120To127
