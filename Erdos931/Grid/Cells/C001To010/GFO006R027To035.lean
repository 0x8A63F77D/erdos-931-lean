module
public import Erdos931.Grid.Cells.C001To010.GFO006Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray027 : [⟨1,1,0,6,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray028 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray029 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray030 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray031 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray032 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray033 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed027To035 : [
  ⟨1,1,0,6,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray027 ray028) (all_append _ _ _ ray029 ray030)) (all_append _ _ _ (all_append _ _ _ ray031 ray032) (all_append _ _ _ ray033 (all_append _ _ _ ray034 ray035))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed027To035

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray036 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray039 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray040 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray041 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray042 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray043 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray044 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed036To044 : [
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray036 ray037) (all_append _ _ _ ray038 ray039)) (all_append _ _ _ (all_append _ _ _ ray040 ray041) (all_append _ _ _ ray042 (all_append _ _ _ ray043 ray044))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed036To044

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray045 : [⟨1,1,1,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray046 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray047 : [⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray048 : [⟨1,1,1,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray049 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray050 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray051 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray052 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray053 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed045To053 : [
  ⟨1,1,1,3,2⟩,
  ⟨1,1,1,4,0⟩,
  ⟨1,1,1,4,1⟩,
  ⟨1,1,1,5,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray045 ray046) (all_append _ _ _ ray047 ray048)) (all_append _ _ _ (all_append _ _ _ ray049 ray050) (all_append _ _ _ ray051 (all_append _ _ _ ray052 ray053))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed045To053
