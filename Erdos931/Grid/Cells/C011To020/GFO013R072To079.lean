module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray072 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray073 : [⟨1,1,2,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray074 : [⟨1,1,2,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray075 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray076 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray077 : [⟨1,1,2,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray078 : [⟨1,1,2,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray079 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed072To079 : [
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,1,3⟩,
  ⟨1,1,2,1,4⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩,
  ⟨1,1,2,2,2⟩,
  ⟨1,1,2,2,3⟩,
  ⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray072 (all_append _ _ _ ray073 (all_append _ _ _ ray074 (all_append _ _ _ ray075 (all_append _ _ _ ray076 (all_append _ _ _ ray077 (all_append _ _ _ ray078 ray079)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed072To079
