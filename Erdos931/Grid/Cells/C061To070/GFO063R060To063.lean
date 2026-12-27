module
public import Erdos931.Grid.Cells.C061To070.GFO063Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063

theorem ray060 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray061 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray062 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray063 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed060To063 : [
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray060 ray061) (all_append _ _ _ ray062 ray063))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063.packed060To063
