module
public import Erdos931.Grid.Cells.C031To040.GFO035Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray072 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray073 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray074 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray075 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray076 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray077 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray078 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray079 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed072To079 : [
  ⟨1,1,3,2,1⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩,
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray072 ray073) (all_append _ _ _ ray074 ray075)) (all_append _ _ _ (all_append _ _ _ ray076 ray077) (all_append _ _ _ ray078 ray079)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed072To079

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray080 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray081 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray082 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray083 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray084 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray085 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray086 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray087 : [⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed080To087 : [
  ⟨1,1,5,0,0⟩,
  ⟨1,1,5,0,1⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,0,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray080 ray081) (all_append _ _ _ ray082 ray083)) (all_append _ _ _ (all_append _ _ _ ray084 ray085) (all_append _ _ _ ray086 ray087)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed080To087

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035

theorem ray088 : [⟨1,2,0,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray089 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray090 : [⟨1,2,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray091 : [⟨1,2,0,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray092 : [⟨1,2,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray093 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray094 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray095 : [⟨1,2,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed088To095 : [
  ⟨1,2,0,0,4⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,0,1,1⟩,
  ⟨1,2,0,1,2⟩,
  ⟨1,2,0,2,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,1,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray088 ray089) (all_append _ _ _ ray090 ray091)) (all_append _ _ _ (all_append _ _ _ ray092 ray093) (all_append _ _ _ ray094 ray095)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.packed088To095
