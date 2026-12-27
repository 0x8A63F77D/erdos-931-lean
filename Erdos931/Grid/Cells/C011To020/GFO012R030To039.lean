module
public import Erdos931.Grid.Cells.C011To020.GFO012Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray030 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray031 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray032 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray033 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray036 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray039 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed030To039 : [
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,0,4⟩,
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩,
  ⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray030 ray031) (all_append _ _ _ ray032 (all_append _ _ _ ray033 ray034))) (all_append _ _ _ (all_append _ _ _ ray035 ray036) (all_append _ _ _ ray037 (all_append _ _ _ ray038 ray039))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed030To039

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray040 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray041 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray042 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray043 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray044 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray045 : [⟨1,1,1,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray046 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray047 : [⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray048 : [⟨1,1,1,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray049 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed040To049 : [
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,1,3,1⟩,
  ⟨1,1,1,3,2⟩,
  ⟨1,1,1,4,0⟩,
  ⟨1,1,1,4,1⟩,
  ⟨1,1,1,5,0⟩,
  ⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray040 ray041) (all_append _ _ _ ray042 (all_append _ _ _ ray043 ray044))) (all_append _ _ _ (all_append _ _ _ ray045 ray046) (all_append _ _ _ ray047 (all_append _ _ _ ray048 ray049))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed040To049

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray050 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray051 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray052 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray053 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray054 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray055 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray056 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray057 : [⟨1,1,2,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray058 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray059 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed050To059 : [
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,1,3⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray050 ray051) (all_append _ _ _ ray052 (all_append _ _ _ ray053 ray054))) (all_append _ _ _ (all_append _ _ _ ray055 ray056) (all_append _ _ _ ray057 (all_append _ _ _ ray058 ray059))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed050To059
