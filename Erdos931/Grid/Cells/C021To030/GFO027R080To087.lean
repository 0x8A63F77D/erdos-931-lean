module
public import Erdos931.Grid.Cells.C021To030.GFO027Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027

theorem ray080 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray081 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray082 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray083 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray084 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray085 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray086 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray087 : [⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed080To087 : [
  ⟨1,1,5,0,0⟩,
  ⟨1,1,5,0,1⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray080 ray081) (all_append _ _ _ ray082 ray083)) (all_append _ _ _ (all_append _ _ _ ray084 ray085) (all_append _ _ _ ray086 ray087)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027.packed080To087
