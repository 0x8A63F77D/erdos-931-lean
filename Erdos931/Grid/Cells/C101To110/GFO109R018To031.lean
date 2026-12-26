module
public import Erdos931.Grid.Cells.C101To110.GFO109Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO109

theorem ray018 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray019 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray020 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray024 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray026 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray027 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray028 : [⟨1,3,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray029 : [⟨1,3,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray030 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed018To031 : [
  ⟨1,1,2,1,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,3,0,0,0⟩,
  ⟨1,3,0,0,1⟩,
  ⟨1,3,1,0,0⟩,
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray018 (all_append _ _ _ ray019 ray020)) (all_append _ _ _ (all_append _ _ _ ray021 ray022) (all_append _ _ _ ray023 ray024))) (all_append _ _ _ (all_append _ _ _ ray025 (all_append _ _ _ ray026 ray027)) (all_append _ _ _ (all_append _ _ _ ray028 ray029) (all_append _ _ _ ray030 ray031))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO109
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO109.packed018To031
