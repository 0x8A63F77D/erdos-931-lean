module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray040 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray041 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray042 : [⟨1,1,1,0,6⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray043 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray044 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray045 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray046 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray047 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed040To047 : [
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,0,6⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray040 (all_append _ _ _ ray041 (all_append _ _ _ ray042 (all_append _ _ _ ray043 (all_append _ _ _ ray044 (all_append _ _ _ ray045 (all_append _ _ _ ray046 ray047)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed040To047
