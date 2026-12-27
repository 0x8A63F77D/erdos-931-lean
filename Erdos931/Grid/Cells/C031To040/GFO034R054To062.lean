module
public import Erdos931.Grid.Cells.C031To040.GFO034Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034

theorem ray054 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray055 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray056 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray057 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray058 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray059 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray060 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray061 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray062 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed054To062 : [
  ⟨1,1,4,1,0⟩,
  ⟨1,1,5,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray054 ray055) (all_append _ _ _ ray056 ray057)) (all_append _ _ _ (all_append _ _ _ ray058 ray059) (all_append _ _ _ ray060 (all_append _ _ _ ray061 ray062))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034.packed054To062

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034

theorem ray063 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray064 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray065 : [⟨2,1,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray066 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray067 : [⟨2,1,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray068 : [⟨2,1,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray069 : [⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed063To069 : [
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,0,2⟩,
  ⟨2,1,0,1,0⟩,
  ⟨2,1,0,1,1⟩,
  ⟨2,1,0,2,0⟩,
  ⟨2,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray063 (all_append _ _ _ ray064 ray065)) (all_append _ _ _ (all_append _ _ _ ray066 ray067) (all_append _ _ _ ray068 ray069)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034.packed063To069
