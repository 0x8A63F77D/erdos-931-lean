module
public import Erdos931.Grid.Cells.C021To030.GFO022Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO022

theorem ray032 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray033 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray034 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray035 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray036 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray038 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray039 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray040 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray041 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray042 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray043 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray044 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray045 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed032To045 : [
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,3,0,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray032 (all_append _ _ _ ray033 ray034)) (all_append _ _ _ (all_append _ _ _ ray035 ray036) (all_append _ _ _ ray037 ray038))) (all_append _ _ _ (all_append _ _ _ ray039 (all_append _ _ _ ray040 ray041)) (all_append _ _ _ (all_append _ _ _ ray042 ray043) (all_append _ _ _ ray044 ray045))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO022
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO022.packed032To045
