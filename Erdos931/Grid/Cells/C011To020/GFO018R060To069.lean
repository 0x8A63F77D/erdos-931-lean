module
public import Erdos931.Grid.Cells.C011To020.GFO018Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018

theorem ray060 : [⟨1,1,2,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray061 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray062 : [⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray063 : [⟨1,1,2,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray064 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray065 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray066 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray067 : [⟨1,1,3,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray068 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray069 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed060To069 : [
  ⟨1,1,2,2,2⟩,
  ⟨1,1,2,3,0⟩,
  ⟨1,1,2,3,1⟩,
  ⟨1,1,2,4,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,0,2⟩,
  ⟨1,1,3,0,3⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray060 ray061) (all_append _ _ _ ray062 (all_append _ _ _ ray063 ray064))) (all_append _ _ _ (all_append _ _ _ ray065 ray066) (all_append _ _ _ ray067 (all_append _ _ _ ray068 ray069))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018.packed060To069
