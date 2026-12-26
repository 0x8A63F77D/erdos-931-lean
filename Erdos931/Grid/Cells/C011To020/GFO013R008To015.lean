module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray008 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray009 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray010 : [⟨1,1,0,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray011 : [⟨1,1,0,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray012 : [⟨1,1,0,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray013 : [⟨1,1,0,1,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray014 : [⟨1,1,0,1,6⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray015 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed008To015 : [
  ⟨1,1,0,1,0⟩,
  ⟨1,1,0,1,1⟩,
  ⟨1,1,0,1,2⟩,
  ⟨1,1,0,1,3⟩,
  ⟨1,1,0,1,4⟩,
  ⟨1,1,0,1,5⟩,
  ⟨1,1,0,1,6⟩,
  ⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray008 (all_append _ _ _ ray009 (all_append _ _ _ ray010 (all_append _ _ _ ray011 (all_append _ _ _ ray012 (all_append _ _ _ ray013 (all_append _ _ _ ray014 ray015)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed008To015
