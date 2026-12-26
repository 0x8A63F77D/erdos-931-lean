module
public import Erdos931.Grid.Cells.C061To070.GFO063Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063

theorem ray010 : [⟨1,1,0,1,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray011 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray012 : [⟨1,1,0,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray013 : [⟨1,1,0,2,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray014 : [⟨1,1,0,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray015 : [⟨1,1,0,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray016 : [⟨1,1,0,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray017 : [⟨1,1,0,3,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray018 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray019 : [⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed010To019 : [
  ⟨1,1,0,1,4⟩,
  ⟨1,1,0,2,0⟩,
  ⟨1,1,0,2,1⟩,
  ⟨1,1,0,2,2⟩,
  ⟨1,1,0,2,3⟩,
  ⟨1,1,0,3,0⟩,
  ⟨1,1,0,3,1⟩,
  ⟨1,1,0,3,2⟩,
  ⟨1,1,0,4,0⟩,
  ⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray010 ray011) (all_append _ _ _ ray012 (all_append _ _ _ ray013 ray014))) (all_append _ _ _ (all_append _ _ _ ray015 ray016) (all_append _ _ _ ray017 (all_append _ _ _ ray018 ray019))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063.packed010To019
