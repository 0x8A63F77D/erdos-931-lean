module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray064 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray065 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray066 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray067 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray068 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray069 : [⟨1,1,2,0,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray070 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray071 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed064To071 : [
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩,
  ⟨1,1,2,0,5⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray064 (all_append _ _ _ ray065 (all_append _ _ _ ray066 (all_append _ _ _ ray067 (all_append _ _ _ ray068 (all_append _ _ _ ray069 (all_append _ _ _ ray070 ray071)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed064To071
