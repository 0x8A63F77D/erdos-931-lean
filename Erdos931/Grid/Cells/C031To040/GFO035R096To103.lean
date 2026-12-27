module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray096 : [⟨1,2,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray097 : [⟨1,2,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray098 : [⟨1,2,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray099 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray100 : [⟨1,2,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray101 : [⟨1,2,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray102 : [⟨1,2,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray103 : [⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed096To103 : [
  ⟨1,2,1,0,3⟩,
  ⟨1,2,1,1,0⟩,
  ⟨1,2,1,1,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,2,2,0,1⟩,
  ⟨1,2,2,0,2⟩,
  ⟨1,2,2,1,0⟩,
  ⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray096 ray097) (all_append _ _ _ ray098 ray099)) (all_append _ _ _ (all_append _ _ _ ray100 ray101) (all_append _ _ _ ray102 ray103)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed096To103

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray104 : [⟨1,2,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray105 : [⟨1,2,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray106 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray107 : [⟨1,3,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray108 : [⟨1,3,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray109 : [⟨1,3,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray110 : [⟨1,3,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray111 : [⟨1,3,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed104To111 : [
  ⟨1,2,3,0,1⟩,
  ⟨1,2,4,0,0⟩,
  ⟨1,3,0,0,0⟩,
  ⟨1,3,0,0,1⟩,
  ⟨1,3,0,0,2⟩,
  ⟨1,3,1,0,0⟩,
  ⟨1,3,1,0,1⟩,
  ⟨1,3,2,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray104 ray105) (all_append _ _ _ ray106 ray107)) (all_append _ _ _ (all_append _ _ _ ray108 ray109) (all_append _ _ _ ray110 ray111)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed104To111

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray112 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray113 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed112To113 : [
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray112 ray113)
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed112To113
