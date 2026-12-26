module
public import Erdos931.Grid.Cells.C011To020.GFO018Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018

theorem ray040 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray041 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray042 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray043 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray044 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray045 : [⟨1,1,1,3,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray046 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray047 : [⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray048 : [⟨1,1,1,5,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray049 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed040To049 : [
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩,
  ⟨1,1,1,3,2⟩,
  ⟨1,1,1,4,0⟩,
  ⟨1,1,1,4,1⟩,
  ⟨1,1,1,5,0⟩,
  ⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray040 ray041) (all_append _ _ _ ray042 (all_append _ _ _ ray043 ray044))) (all_append _ _ _ (all_append _ _ _ ray045 ray046) (all_append _ _ _ ray047 (all_append _ _ _ ray048 ray049))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018.packed040To049
