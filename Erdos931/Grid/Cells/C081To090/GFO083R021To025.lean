module
public import Erdos931.Grid.Cells.C081To090.GFO083Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO083

theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray024 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed021To025 : [
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray021 ray022) (all_append _ _ _ ray023 (all_append _ _ _ ray024 ray025)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO083
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO083.packed021To025
