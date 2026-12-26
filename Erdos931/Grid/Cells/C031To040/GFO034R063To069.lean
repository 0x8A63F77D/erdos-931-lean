module
public import Erdos931.Grid.Cells.C031To040.GFO034Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034

theorem ray063 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray064 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray065 : [⟨2,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray066 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray067 : [⟨2,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray068 : [⟨2,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray069 : [⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed063To069 : [
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,0,2⟩,
  ⟨2,1,0,1,0⟩,
  ⟨2,1,0,1,1⟩,
  ⟨2,1,0,2,0⟩,
  ⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray063 (all_append _ _ _ ray064 ray065)) (all_append _ _ _ (all_append _ _ _ ray066 ray067) (all_append _ _ _ ray068 ray069)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034.packed063To069
