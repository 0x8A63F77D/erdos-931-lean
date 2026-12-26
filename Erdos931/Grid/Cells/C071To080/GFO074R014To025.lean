module
public import Erdos931.Grid.Cells.C071To080.GFO074Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO074

theorem ray014 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray015 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray016 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray017 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray018 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray019 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray020 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray023 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray024 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray025 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed014To025 : [
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray014 (all_append _ _ _ ray015 ray016)) (all_append _ _ _ ray017 (all_append _ _ _ ray018 ray019))) (all_append _ _ _ (all_append _ _ _ ray020 (all_append _ _ _ ray021 ray022)) (all_append _ _ _ ray023 (all_append _ _ _ ray024 ray025))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO074
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO074.packed014To025
