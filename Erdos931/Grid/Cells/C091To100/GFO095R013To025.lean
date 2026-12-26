module
public import Erdos931.Grid.Cells.C091To100.GFO095Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO095

theorem ray013 : [⟨1,1,0,3,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray014 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray015 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray016 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray017 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray018 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray019 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray020 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray024 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed013To025 : [
  ⟨1,1,0,3,1⟩,
  ⟨1,1,0,4,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray013 (all_append _ _ _ ray014 ray015)) (all_append _ _ _ ray016 (all_append _ _ _ ray017 ray018))) (all_append _ _ _ (all_append _ _ _ ray019 (all_append _ _ _ ray020 ray021)) (all_append _ _ _ (all_append _ _ _ ray022 ray023) (all_append _ _ _ ray024 ray025))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO095
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO095.packed013To025
