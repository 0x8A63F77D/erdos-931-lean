module
public import Erdos931.Grid.Cells.C011To020.GFO012Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray090 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray091 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray092 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray093 : [⟨2,1,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray094 : [⟨2,1,0,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray095 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray096 : [⟨2,1,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray097 : [⟨2,1,0,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray098 : [⟨2,1,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray099 : [⟨2,1,0,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed090To099 : [
  ⟨1,2,2,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,0,2⟩,
  ⟨2,1,0,0,3⟩,
  ⟨2,1,0,1,0⟩,
  ⟨2,1,0,1,1⟩,
  ⟨2,1,0,1,2⟩,
  ⟨2,1,0,2,0⟩,
  ⟨2,1,0,2,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray090 ray091) (all_append _ _ _ ray092 (all_append _ _ _ ray093 ray094))) (all_append _ _ _ (all_append _ _ _ ray095 ray096) (all_append _ _ _ ray097 (all_append _ _ _ ray098 ray099))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed090To099

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray100 : [⟨2,1,0,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray101 : [⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray102 : [⟨2,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray103 : [⟨2,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray104 : [⟨3,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed100To104 : [
  ⟨2,1,0,3,0⟩,
  ⟨2,1,1,0,0⟩,
  ⟨2,1,1,0,1⟩,
  ⟨2,1,1,1,0⟩,
  ⟨3,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray100 ray101) (all_append _ _ _ ray102 (all_append _ _ _ ray103 ray104)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed100To104
