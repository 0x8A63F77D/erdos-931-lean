module
public import Erdos931.Grid.Cells.C021To030.GFO027Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027

theorem ray112 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray113 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray114 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray115 : [⟨2,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray116 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray117 : [⟨2,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray118 : [⟨2,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray119 : [⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed112To119 : [
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,0,2⟩,
  ⟨2,1,0,1,0⟩,
  ⟨2,1,0,1,1⟩,
  ⟨2,1,0,2,0⟩,
  ⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray112 ray113) (all_append _ _ _ ray114 ray115)) (all_append _ _ _ (all_append _ _ _ ray116 ray117) (all_append _ _ _ ray118 ray119)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027.packed112To119
