module
public import Erdos931.Grid.Cells.C011To020.GFO012Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray050 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray051 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray052 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray053 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray054 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray055 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray056 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray057 : [⟨1,1,2,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray058 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray059 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed050To059 : [
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,1,3⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray050 ray051) (all_append _ _ _ ray052 (all_append _ _ _ ray053 ray054))) (all_append _ _ _ (all_append _ _ _ ray055 ray056) (all_append _ _ _ ray057 (all_append _ _ _ ray058 ray059))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed050To059
