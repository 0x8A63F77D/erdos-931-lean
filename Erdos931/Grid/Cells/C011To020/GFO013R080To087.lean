module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray080 : [⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray081 : [⟨1,1,2,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray082 : [⟨1,1,2,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray083 : [⟨1,1,2,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray084 : [⟨1,1,2,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray085 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray086 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray087 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed080To087 : [
  ⟨1,1,2,3,1⟩,
  ⟨1,1,2,3,2⟩,
  ⟨1,1,2,4,0⟩,
  ⟨1,1,2,4,1⟩,
  ⟨1,1,2,5,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray080 (all_append _ _ _ ray081 (all_append _ _ _ ray082 (all_append _ _ _ ray083 (all_append _ _ _ ray084 (all_append _ _ _ ray085 (all_append _ _ _ ray086 ray087)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed080To087

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray088 : [⟨1,1,3,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray089 : [⟨1,1,3,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray090 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray091 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray092 : [⟨1,1,3,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray093 : [⟨1,1,3,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray094 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray095 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed088To095 : [
  ⟨1,1,3,0,3⟩,
  ⟨1,1,3,0,4⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩,
  ⟨1,1,3,1,2⟩,
  ⟨1,1,3,1,3⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray088 (all_append _ _ _ ray089 (all_append _ _ _ ray090 (all_append _ _ _ ray091 (all_append _ _ _ ray092 (all_append _ _ _ ray093 (all_append _ _ _ ray094 ray095)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed088To095

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray096 : [⟨1,1,3,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray097 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray098 : [⟨1,1,3,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray099 : [⟨1,1,3,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray100 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray101 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray102 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray103 : [⟨1,1,4,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed096To103 : [
  ⟨1,1,3,2,2⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,3,3,1⟩,
  ⟨1,1,3,4,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩,
  ⟨1,1,4,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray096 (all_append _ _ _ ray097 (all_append _ _ _ ray098 (all_append _ _ _ ray099 (all_append _ _ _ ray100 (all_append _ _ _ ray101 (all_append _ _ _ ray102 ray103)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed096To103
