module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray016 : [⟨1,1,0,2,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray017 : [⟨1,1,0,2,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray018 : [⟨1,1,0,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray019 : [⟨1,1,0,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray020 : [⟨1,1,0,3,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,1,0,3,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed016To023 : [
  ⟨1,1,0,2,3⟩,
  ⟨1,1,0,2,4⟩,
  ⟨1,1,0,3,0⟩,
  ⟨1,1,0,3,1⟩,
  ⟨1,1,0,3,2⟩,
  ⟨1,1,0,3,3⟩,
  ⟨1,1,0,4,0⟩,
  ⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray016 ray017) (all_append _ _ _ ray018 ray019)) (all_append _ _ _ (all_append _ _ _ ray020 ray021) (all_append _ _ _ ray022 ray023)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed016To023
