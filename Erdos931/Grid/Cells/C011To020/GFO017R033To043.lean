module
public import Erdos931.Grid.Cells.C011To020.GFO017Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

theorem ray033 : [⟨1,1,1,0,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray036 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,1,1,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨1,1,1,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray039 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray040 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray041 : [⟨1,1,1,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray042 : [⟨1,1,1,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray043 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed033To043 : [
  ⟨1,1,1,0,5⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,1,3⟩,
  ⟨1,1,1,1,4⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,2,2⟩,
  ⟨1,1,1,2,3⟩,
  ⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray033 ray034) (all_append _ _ _ ray035 (all_append _ _ _ ray036 ray037))) (all_append _ _ _ (all_append _ _ _ ray038 (all_append _ _ _ ray039 ray040)) (all_append _ _ _ ray041 (all_append _ _ _ ray042 ray043))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.packed033To043

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

theorem ray044 : [⟨1,1,1,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray045 : [⟨1,1,1,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray046 : [⟨1,1,1,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray047 : [⟨1,1,1,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray048 : [⟨1,1,1,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray049 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray050 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray051 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray052 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray053 : [⟨1,1,2,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray054 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed044To054 : [
  ⟨1,1,1,3,1⟩,
  ⟨1,1,1,3,2⟩,
  ⟨1,1,1,4,0⟩,
  ⟨1,1,1,4,1⟩,
  ⟨1,1,1,5,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,0,4⟩,
  ⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray044 ray045) (all_append _ _ _ ray046 (all_append _ _ _ ray047 ray048))) (all_append _ _ _ (all_append _ _ _ ray049 (all_append _ _ _ ray050 ray051)) (all_append _ _ _ ray052 (all_append _ _ _ ray053 ray054))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.packed044To054

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

theorem ray055 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray056 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray057 : [⟨1,1,2,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray058 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray059 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray060 : [⟨1,1,2,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray061 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray062 : [⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray063 : [⟨1,1,2,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray064 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray065 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed055To065 : [
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,1,3⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩,
  ⟨1,1,2,2,2⟩,
  ⟨1,1,2,3,0⟩,
  ⟨1,1,2,3,1⟩,
  ⟨1,1,2,4,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray055 ray056) (all_append _ _ _ ray057 (all_append _ _ _ ray058 ray059))) (all_append _ _ _ (all_append _ _ _ ray060 (all_append _ _ _ ray061 ray062)) (all_append _ _ _ ray063 (all_append _ _ _ ray064 ray065))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.packed055To065
