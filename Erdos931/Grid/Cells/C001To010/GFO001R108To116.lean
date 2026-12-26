module
public import Erdos931.Grid.Cells.C001To010.GFO001Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

theorem ray108 : [⟨1,3,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray109 : [⟨1,3,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray110 : [⟨1,3,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray111 : [⟨1,3,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray112 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray113 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray114 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray115 : [⟨2,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray116 : [⟨2,1,0,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed108To116 : [
  ⟨1,3,0,0,2⟩,
  ⟨1,3,1,0,0⟩,
  ⟨1,3,1,0,1⟩,
  ⟨1,3,2,0,0⟩,
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,0,2⟩,
  ⟨2,1,0,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray108 ray109) (all_append _ _ _ ray110 ray111)) (all_append _ _ _ (all_append _ _ _ ray112 ray113) (all_append _ _ _ ray114 (all_append _ _ _ ray115 ray116))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.packed108To116
