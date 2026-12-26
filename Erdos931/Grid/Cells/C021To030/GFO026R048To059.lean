module
public import Erdos931.Grid.Cells.C021To030.GFO026Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026

theorem ray048 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray049 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray050 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray051 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray052 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray053 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray054 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray055 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray056 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray057 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray058 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray059 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed048To059 : [
  ⟨1,1,3,0,2⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,1,0⟩,
  ⟨1,1,5,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray048 (all_append _ _ _ ray049 ray050)) (all_append _ _ _ ray051 (all_append _ _ _ ray052 ray053))) (all_append _ _ _ (all_append _ _ _ ray054 (all_append _ _ _ ray055 ray056)) (all_append _ _ _ ray057 (all_append _ _ _ ray058 ray059))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026.packed048To059
