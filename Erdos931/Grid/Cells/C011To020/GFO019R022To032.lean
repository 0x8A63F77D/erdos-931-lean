module
public import Erdos931.Grid.Cells.C011To020.GFO019Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019

theorem ray022 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray024 : [⟨1,1,0,4,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨1,1,0,5,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray026 : [⟨1,1,0,5,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray027 : [⟨1,1,0,6,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray028 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray029 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray030 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray032 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed022To032 : [
  ⟨1,1,0,4,0⟩,
  ⟨1,1,0,4,1⟩,
  ⟨1,1,0,4,2⟩,
  ⟨1,1,0,5,0⟩,
  ⟨1,1,0,5,1⟩,
  ⟨1,1,0,6,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray022 ray023) (all_append _ _ _ ray024 (all_append _ _ _ ray025 ray026))) (all_append _ _ _ (all_append _ _ _ ray027 (all_append _ _ _ ray028 ray029)) (all_append _ _ _ ray030 (all_append _ _ _ ray031 ray032))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019.packed022To032
