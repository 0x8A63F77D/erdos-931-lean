module
public import Erdos931.Grid.Cells.C061To070.GFO063Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063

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

theorem packed020To029 : [
  ⟨1,1,0,5,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray020 ray021) (all_append _ _ _ ray022 (all_append _ _ _ ray023 ray024))) (all_append _ _ _ (all_append _ _ _ ray025 ray026) (all_append _ _ _ ray027 (all_append _ _ _ ray028 ray029))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063.packed020To029
