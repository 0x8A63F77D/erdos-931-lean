module
public import Erdos931.Grid.Cells.C201To210.GFO207Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207

theorem ray016 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray017 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray018 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray019 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray020 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed016To022 : [
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray016 (all_append _ _ _ ray017 ray018)) (all_append _ _ _ (all_append _ _ _ ray019 ray020) (all_append _ _ _ ray021 ray022)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207.packed016To022
