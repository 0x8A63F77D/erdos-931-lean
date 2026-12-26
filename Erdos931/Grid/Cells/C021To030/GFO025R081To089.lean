module
public import Erdos931.Grid.Cells.C021To030.GFO025Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO025

theorem ray081 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray082 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray083 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray084 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray085 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray086 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray087 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray088 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray089 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed081To089 : [
  ⟨1,1,5,0,1⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray081 ray082) (all_append _ _ _ ray083 ray084)) (all_append _ _ _ (all_append _ _ _ ray085 ray086) (all_append _ _ _ ray087 (all_append _ _ _ ray088 ray089))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO025
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO025.packed081To089
