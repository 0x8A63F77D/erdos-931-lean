module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray104 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray105 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray106 : [⟨1,1,4,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray107 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray108 : [⟨1,1,4,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray109 : [⟨1,1,4,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray110 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray111 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed104To111 : [
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,1,2⟩,
  ⟨1,1,4,2,0⟩,
  ⟨1,1,4,2,1⟩,
  ⟨1,1,4,3,0⟩,
  ⟨1,1,5,0,0⟩,
  ⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray104 (all_append _ _ _ ray105 (all_append _ _ _ ray106 (all_append _ _ _ ray107 (all_append _ _ _ ray108 (all_append _ _ _ ray109 (all_append _ _ _ ray110 ray111)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed104To111

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray112 : [⟨1,1,5,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray113 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray114 : [⟨1,1,5,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray115 : [⟨1,1,5,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray116 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray117 : [⟨1,1,6,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray118 : [⟨1,1,6,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray119 : [⟨1,1,7,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed112To119 : [
  ⟨1,1,5,0,2⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,5,1,1⟩,
  ⟨1,1,5,2,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,1,6,0,1⟩,
  ⟨1,1,6,1,0⟩,
  ⟨1,1,7,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray112 (all_append _ _ _ ray113 (all_append _ _ _ ray114 (all_append _ _ _ ray115 (all_append _ _ _ ray116 (all_append _ _ _ ray117 (all_append _ _ _ ray118 ray119)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed112To119

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray120 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray121 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray122 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray123 : [⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray124 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray125 : [⟨1,2,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray126 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray127 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed120To127 : [
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,0,3⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,0,1,1⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray120 (all_append _ _ _ ray121 (all_append _ _ _ ray122 (all_append _ _ _ ray123 (all_append _ _ _ ray124 (all_append _ _ _ ray125 (all_append _ _ _ ray126 ray127)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed120To127
