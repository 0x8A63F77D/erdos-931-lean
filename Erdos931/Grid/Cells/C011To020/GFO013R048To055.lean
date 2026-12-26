module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray048 : [⟨1,1,1,1,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray049 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray050 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray051 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray052 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray053 : [⟨1,1,1,2,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray054 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray055 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed048To055 : [
  ⟨1,1,1,1,5⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,2,4⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray048 (all_append _ _ _ ray049 (all_append _ _ _ ray050 (all_append _ _ _ ray051 (all_append _ _ _ ray052 (all_append _ _ _ ray053 (all_append _ _ _ ray054 ray055)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed048To055
