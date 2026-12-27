module
public import Erdos931.Grid.Cells.C001To010.GFO006Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray054 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray055 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray056 : [⟨1,1,2,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray057 : [⟨1,1,2,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray058 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray059 : [⟨1,1,2,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray060 : [⟨1,1,2,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray061 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray062 : [⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed054To062 : [
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,1,2⟩,
  ⟨1,1,2,1,3⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,2,2,1⟩,
  ⟨1,1,2,2,2⟩,
  ⟨1,1,2,3,0⟩,
  ⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray054 ray055) (all_append _ _ _ ray056 ray057)) (all_append _ _ _ (all_append _ _ _ ray058 ray059) (all_append _ _ _ ray060 (all_append _ _ _ ray061 ray062))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed054To062

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray063 : [⟨1,1,2,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray064 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray065 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray066 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray067 : [⟨1,1,3,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray068 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray069 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray070 : [⟨1,1,3,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray071 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed063To071 : [
  ⟨1,1,2,4,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,0,2⟩,
  ⟨1,1,3,0,3⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩,
  ⟨1,1,3,1,2⟩,
  ⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray063 ray064) (all_append _ _ _ ray065 ray066)) (all_append _ _ _ (all_append _ _ _ ray067 ray068) (all_append _ _ _ ray069 (all_append _ _ _ ray070 ray071))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed063To071

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray072 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray073 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray074 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray075 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray076 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray077 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray078 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray079 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray080 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed072To080 : [
  ⟨1,1,3,2,1⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩,
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,2,0⟩,
  ⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray072 ray073) (all_append _ _ _ ray074 ray075)) (all_append _ _ _ (all_append _ _ _ ray076 ray077) (all_append _ _ _ ray078 (all_append _ _ _ ray079 ray080))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed072To080
