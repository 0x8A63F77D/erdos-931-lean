module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray024 : [⟨1,1,0,4,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray025 : [⟨1,1,0,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray026 : [⟨1,1,0,5,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray027 : [⟨1,1,0,6,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray028 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray029 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray030 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray031 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed024To031 : [
  ⟨1,1,0,4,2⟩,
  ⟨1,1,0,5,0⟩,
  ⟨1,1,0,5,1⟩,
  ⟨1,1,0,6,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray024 ray025) (all_append _ _ _ ray026 ray027)) (all_append _ _ _ (all_append _ _ _ ray028 ray029) (all_append _ _ _ ray030 ray031)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed024To031

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray032 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray033 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray036 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray039 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed032To039 : [
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩,
  ⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray032 ray033) (all_append _ _ _ ray034 ray035)) (all_append _ _ _ (all_append _ _ _ ray036 ray037) (all_append _ _ _ ray038 ray039)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed032To039

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray040 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray041 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray042 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray043 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray044 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray045 : [⟨1,1,1,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray046 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray047 : [⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed040To047 : [
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩,
  ⟨1,1,1,3,2⟩,
  ⟨1,1,1,4,0⟩,
  ⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray040 ray041) (all_append _ _ _ ray042 ray043)) (all_append _ _ _ (all_append _ _ _ ray044 ray045) (all_append _ _ _ ray046 ray047)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed040To047
