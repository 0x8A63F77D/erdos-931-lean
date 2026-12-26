module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray096 : [⟨1,1,3,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray097 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray098 : [⟨1,1,3,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray099 : [⟨1,1,3,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray100 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray101 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray102 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray103 : [⟨1,1,4,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed096To103 : [
  ⟨1,1,3,2,2⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,3,3,1⟩,
  ⟨1,1,3,4,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩,
  ⟨1,1,4,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray096 (all_append _ _ _ ray097 (all_append _ _ _ ray098 (all_append _ _ _ ray099 (all_append _ _ _ ray100 (all_append _ _ _ ray101 (all_append _ _ _ ray102 ray103)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed096To103
