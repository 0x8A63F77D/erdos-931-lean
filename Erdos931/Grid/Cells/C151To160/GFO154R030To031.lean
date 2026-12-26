module
public import Erdos931.Grid.Cells.C151To160.GFO154Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154

theorem ray030 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray031 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed030To031 : [
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray030 ray031)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154.packed030To031
