module
public import Erdos931.Grid.Cells.C001To010.GFO002Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO002

theorem ray018 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray019 : [⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray020 : [⟨1,1,0,5,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray024 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray026 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray027 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray028 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray029 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray030 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray032 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray033 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray034 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray035 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed018To035 : [
  ⟨1,1,0,4,0⟩,
  ⟨1,1,0,4,1⟩,
  ⟨1,1,0,5,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩,
  ⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray018 ray019) (all_append _ _ _ ray020 ray021)) (all_append _ _ _ (all_append _ _ _ ray022 ray023) (all_append _ _ _ ray024 (all_append _ _ _ ray025 ray026)))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray027 ray028) (all_append _ _ _ ray029 ray030)) (all_append _ _ _ (all_append _ _ _ ray031 ray032) (all_append _ _ _ ray033 (all_append _ _ _ ray034 ray035)))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO002
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO002.packed018To035
