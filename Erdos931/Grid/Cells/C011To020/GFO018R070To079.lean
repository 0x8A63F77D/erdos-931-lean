module
public import Erdos931.Grid.Cells.C011To020.GFO018Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018

theorem ray070 : [⟨1,1,3,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray071 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray072 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray073 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray074 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray075 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray076 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray077 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray078 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray079 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed070To079 : [
  ⟨1,1,3,1,2⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,3,2,1⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩,
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray070 ray071) (all_append _ _ _ ray072 (all_append _ _ _ ray073 ray074))) (all_append _ _ _ (all_append _ _ _ ray075 ray076) (all_append _ _ _ ray077 (all_append _ _ _ ray078 ray079))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018.packed070To079
