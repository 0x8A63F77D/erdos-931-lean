module
public import Erdos931.Grid.Cells.C011To020.GFO019Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019

theorem ray066 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray067 : [⟨1,1,3,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray068 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray069 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray070 : [⟨1,1,3,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray071 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray072 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray073 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray074 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray075 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray076 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed066To076 : [
  ⟨1,1,3,0,2⟩,
  ⟨1,1,3,0,3⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩,
  ⟨1,1,3,1,2⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,3,2,1⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray066 ray067) (all_append _ _ _ ray068 (all_append _ _ _ ray069 ray070))) (all_append _ _ _ (all_append _ _ _ ray071 (all_append _ _ _ ray072 ray073)) (all_append _ _ _ ray074 (all_append _ _ _ ray075 ray076))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019.packed066To076
