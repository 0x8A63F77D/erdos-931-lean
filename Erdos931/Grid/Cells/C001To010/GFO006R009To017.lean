module
public import Erdos931.Grid.Cells.C001To010.GFO006Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray009 : [⟨1,1,0,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray010 : [⟨1,1,0,1,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray011 : [⟨1,1,0,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray012 : [⟨1,1,0,1,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray013 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray014 : [⟨1,1,0,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray015 : [⟨1,1,0,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray016 : [⟨1,1,0,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray017 : [⟨1,1,0,2,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed009To017 : [
  ⟨1,1,0,1,2⟩,
  ⟨1,1,0,1,3⟩,
  ⟨1,1,0,1,4⟩,
  ⟨1,1,0,1,5⟩,
  ⟨1,1,0,2,0⟩,
  ⟨1,1,0,2,1⟩,
  ⟨1,1,0,2,2⟩,
  ⟨1,1,0,2,3⟩,
  ⟨1,1,0,2,4⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray009 ray010) (all_append _ _ _ ray011 ray012)) (all_append _ _ _ (all_append _ _ _ ray013 ray014) (all_append _ _ _ ray015 (all_append _ _ _ ray016 ray017))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed009To017
