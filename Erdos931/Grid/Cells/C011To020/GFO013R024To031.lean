module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray024 : [⟨1,1,0,3,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨1,1,0,3,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray026 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray027 : [⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray028 : [⟨1,1,0,4,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray029 : [⟨1,1,0,4,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray030 : [⟨1,1,0,5,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨1,1,0,5,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed024To031 : [
  ⟨1,1,0,3,3⟩,
  ⟨1,1,0,3,4⟩,
  ⟨1,1,0,4,0⟩,
  ⟨1,1,0,4,1⟩,
  ⟨1,1,0,4,2⟩,
  ⟨1,1,0,4,3⟩,
  ⟨1,1,0,5,0⟩,
  ⟨1,1,0,5,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray024 (all_append _ _ _ ray025 (all_append _ _ _ ray026 (all_append _ _ _ ray027 (all_append _ _ _ ray028 (all_append _ _ _ ray029 (all_append _ _ _ ray030 ray031)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed024To031
