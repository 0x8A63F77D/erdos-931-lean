module
public import Erdos931.Grid.Cells.C011To020.GFO015Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015

theorem ray055 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray056 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray057 : [⟨1,1,2,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray058 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray059 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray060 : [⟨1,1,2,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray061 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray062 : [⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray063 : [⟨1,1,2,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray064 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray065 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed055To065 : [
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,1,3⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩,
  ⟨1,1,2,2,2⟩,
  ⟨1,1,2,3,0⟩,
  ⟨1,1,2,3,1⟩,
  ⟨1,1,2,4,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray055 ray056) (all_append _ _ _ ray057 (all_append _ _ _ ray058 ray059))) (all_append _ _ _ (all_append _ _ _ ray060 (all_append _ _ _ ray061 ray062)) (all_append _ _ _ ray063 (all_append _ _ _ ray064 ray065))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015.packed055To065
