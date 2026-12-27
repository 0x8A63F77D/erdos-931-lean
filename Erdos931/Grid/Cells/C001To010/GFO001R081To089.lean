module
public import Erdos931.Grid.Cells.C001To010.GFO001Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

theorem ray081 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray082 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray083 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray084 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray085 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray086 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray087 : [⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray088 : [⟨1,2,0,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray089 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed081To089 : [
  ⟨1,1,5,0,1⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,0,3⟩,
  ⟨1,2,0,0,4⟩,
  ⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray081 ray082) (all_append _ _ _ ray083 ray084)) (all_append _ _ _ (all_append _ _ _ ray085 ray086) (all_append _ _ _ ray087 (all_append _ _ _ ray088 ray089))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.packed081To089

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

theorem ray090 : [⟨1,2,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray091 : [⟨1,2,0,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray092 : [⟨1,2,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray093 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray094 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray095 : [⟨1,2,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray096 : [⟨1,2,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray097 : [⟨1,2,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray098 : [⟨1,2,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed090To098 : [
  ⟨1,2,0,1,1⟩,
  ⟨1,2,0,1,2⟩,
  ⟨1,2,0,2,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,1,0,2⟩,
  ⟨1,2,1,0,3⟩,
  ⟨1,2,1,1,0⟩,
  ⟨1,2,1,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray090 ray091) (all_append _ _ _ ray092 ray093)) (all_append _ _ _ (all_append _ _ _ ray094 ray095) (all_append _ _ _ ray096 (all_append _ _ _ ray097 ray098))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.packed090To098

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

theorem ray099 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray100 : [⟨1,2,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray101 : [⟨1,2,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray102 : [⟨1,2,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray103 : [⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray104 : [⟨1,2,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray105 : [⟨1,2,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray106 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray107 : [⟨1,3,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed099To107 : [
  ⟨1,2,2,0,0⟩,
  ⟨1,2,2,0,1⟩,
  ⟨1,2,2,0,2⟩,
  ⟨1,2,2,1,0⟩,
  ⟨1,2,3,0,0⟩,
  ⟨1,2,3,0,1⟩,
  ⟨1,2,4,0,0⟩,
  ⟨1,3,0,0,0⟩,
  ⟨1,3,0,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray099 ray100) (all_append _ _ _ ray101 ray102)) (all_append _ _ _ (all_append _ _ _ ray103 ray104) (all_append _ _ _ ray105 (all_append _ _ _ ray106 ray107))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.packed099To107
