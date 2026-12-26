module
public import Erdos931.Grid.Cells.C001To010.GFO002Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO002

theorem ray036 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray037 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray038 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray039 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray040 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray041 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray042 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray043 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray044 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray045 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray046 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray047 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray048 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray049 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray050 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray051 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray052 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray053 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed036To053 : [
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩,
  ⟨1,1,2,3,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,0,2⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray036 ray037) (all_append _ _ _ ray038 ray039)) (all_append _ _ _ (all_append _ _ _ ray040 ray041) (all_append _ _ _ ray042 (all_append _ _ _ ray043 ray044)))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray045 ray046) (all_append _ _ _ ray047 ray048)) (all_append _ _ _ (all_append _ _ _ ray049 ray050) (all_append _ _ _ ray051 (all_append _ _ _ ray052 ray053)))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO002
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO002.packed036To053
