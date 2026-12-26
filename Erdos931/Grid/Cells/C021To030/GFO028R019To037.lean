module
public import Erdos931.Grid.Cells.C021To030.GFO028Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO028

theorem ray019 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray020 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray024 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray026 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray027 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray028 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray029 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray030 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray032 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray033 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray034 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray035 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray036 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed019To037 : [
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray019 ray020) (all_append _ _ _ ray021 ray022)) (all_append _ _ _ (all_append _ _ _ ray023 ray024) (all_append _ _ _ ray025 (all_append _ _ _ ray026 ray027)))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray028 ray029) (all_append _ _ _ ray030 (all_append _ _ _ ray031 ray032))) (all_append _ _ _ (all_append _ _ _ ray033 ray034) (all_append _ _ _ ray035 (all_append _ _ _ ray036 ray037)))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO028
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO028.packed019To037
