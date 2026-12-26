module
public import Erdos931.Grid.Cells.C001To010.GFO001Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

theorem ray072 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray073 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray074 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray075 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray076 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray077 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray078 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray079 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray080 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed072To080 : [
  ⟨1,1,3,2,1⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩,
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,2,0⟩,
  ⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray072 ray073) (all_append _ _ _ ray074 ray075)) (all_append _ _ _ (all_append _ _ _ ray076 ray077) (all_append _ _ _ ray078 (all_append _ _ _ ray079 ray080))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.packed072To080
