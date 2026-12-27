module
public import Erdos931.Grid.Cells.C011To020.GFO017Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

theorem ray099 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray100 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed099To100 : [
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray099 ray100)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.packed099To100
