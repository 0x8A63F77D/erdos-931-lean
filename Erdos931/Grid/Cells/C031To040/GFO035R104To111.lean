module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray104 : [⟨1,2,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray105 : [⟨1,2,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray106 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray107 : [⟨1,3,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray108 : [⟨1,3,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray109 : [⟨1,3,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray110 : [⟨1,3,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray111 : [⟨1,3,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed104To111 : [
  ⟨1,2,3,0,1⟩,
  ⟨1,2,4,0,0⟩,
  ⟨1,3,0,0,0⟩,
  ⟨1,3,0,0,1⟩,
  ⟨1,3,0,0,2⟩,
  ⟨1,3,1,0,0⟩,
  ⟨1,3,1,0,1⟩,
  ⟨1,3,2,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray104 ray105) (all_append _ _ _ ray106 ray107)) (all_append _ _ _ (all_append _ _ _ ray108 ray109) (all_append _ _ _ ray110 ray111)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed104To111
