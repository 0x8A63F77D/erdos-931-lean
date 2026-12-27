module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray032 : [⟨1,1,0,5,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray033 : [⟨1,1,0,6,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,0,6,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,1,0,7,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray036 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray039 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed032To039 : [
  ⟨1,1,0,5,2⟩,
  ⟨1,1,0,6,0⟩,
  ⟨1,1,0,6,1⟩,
  ⟨1,1,0,7,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray032 (all_append _ _ _ ray033 (all_append _ _ _ ray034 (all_append _ _ _ ray035 (all_append _ _ _ ray036 (all_append _ _ _ ray037 (all_append _ _ _ ray038 ray039)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed032To039

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray040 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray041 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray042 : [⟨1,1,1,0,6⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray043 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray044 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray045 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray046 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray047 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed040To047 : [
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,0,6⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray040 (all_append _ _ _ ray041 (all_append _ _ _ ray042 (all_append _ _ _ ray043 (all_append _ _ _ ray044 (all_append _ _ _ ray045 (all_append _ _ _ ray046 ray047)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed040To047

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray048 : [⟨1,1,1,1,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray049 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray050 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray051 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray052 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray053 : [⟨1,1,1,2,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray054 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray055 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed048To055 : [
  ⟨1,1,1,1,5⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,2,4⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray048 (all_append _ _ _ ray049 (all_append _ _ _ ray050 (all_append _ _ _ ray051 (all_append _ _ _ ray052 (all_append _ _ _ ray053 (all_append _ _ _ ray054 ray055)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed048To055
