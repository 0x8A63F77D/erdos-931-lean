module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray112 : [⟨1,1,5,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray113 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray114 : [⟨1,1,5,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray115 : [⟨1,1,5,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray116 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray117 : [⟨1,1,6,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray118 : [⟨1,1,6,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray119 : [⟨1,1,7,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed112To119 : [
  ⟨1,1,5,0,2⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,5,1,1⟩,
  ⟨1,1,5,2,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,1,6,0,1⟩,
  ⟨1,1,6,1,0⟩,
  ⟨1,1,7,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray112 (all_append _ _ _ ray113 (all_append _ _ _ ray114 (all_append _ _ _ ray115 (all_append _ _ _ ray116 (all_append _ _ _ ray117 (all_append _ _ _ ray118 ray119)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed112To119
