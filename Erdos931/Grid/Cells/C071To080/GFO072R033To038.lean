module
public import Erdos931.Grid.Cells.C071To080.GFO072Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO072

theorem ray033 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray036 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed033To038 : [
  ⟨1,1,3,1,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray033 (all_append _ _ _ ray034 ray035)) (all_append _ _ _ ray036 (all_append _ _ _ ray037 ray038)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO072
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO072.packed033To038
