module
public import Erdos931.Grid.Cells.C021To030.GFO026Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026

theorem ray036 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray039 : [⟨1,1,2,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray040 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray041 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray042 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray043 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray044 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray045 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray046 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray047 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed036To047 : [
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,0,3⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩,
  ⟨1,1,2,3,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray036 (all_append _ _ _ ray037 ray038)) (all_append _ _ _ ray039 (all_append _ _ _ ray040 ray041))) (all_append _ _ _ (all_append _ _ _ ray042 (all_append _ _ _ ray043 ray044)) (all_append _ _ _ ray045 (all_append _ _ _ ray046 ray047))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026.packed036To047

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026

theorem ray048 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray049 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray050 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray051 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray052 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray053 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray054 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray055 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray056 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray057 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray058 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray059 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed048To059 : [
  ⟨1,1,3,0,2⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,1,0⟩,
  ⟨1,1,5,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray048 (all_append _ _ _ ray049 ray050)) (all_append _ _ _ ray051 (all_append _ _ _ ray052 ray053))) (all_append _ _ _ (all_append _ _ _ ray054 (all_append _ _ _ ray055 ray056)) (all_append _ _ _ ray057 (all_append _ _ _ ray058 ray059))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026.packed048To059

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026

theorem ray060 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray061 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray062 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray063 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray064 : [⟨2,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray065 : [⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed060To065 : [
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨2,1,0,0,0⟩,
  ⟨2,1,0,0,1⟩,
  ⟨2,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray060 (all_append _ _ _ ray061 ray062)) (all_append _ _ _ ray063 (all_append _ _ _ ray064 ray065)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026.packed060To065
