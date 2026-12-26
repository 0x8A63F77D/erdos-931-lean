module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray104 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray105 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray106 : [⟨1,1,4,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray107 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray108 : [⟨1,1,4,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray109 : [⟨1,1,4,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray110 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray111 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed104To111 : [
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,1,2⟩,
  ⟨1,1,4,2,0⟩,
  ⟨1,1,4,2,1⟩,
  ⟨1,1,4,3,0⟩,
  ⟨1,1,5,0,0⟩,
  ⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray104 (all_append _ _ _ ray105 (all_append _ _ _ ray106 (all_append _ _ _ ray107 (all_append _ _ _ ray108 (all_append _ _ _ ray109 (all_append _ _ _ ray110 ray111)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed104To111
