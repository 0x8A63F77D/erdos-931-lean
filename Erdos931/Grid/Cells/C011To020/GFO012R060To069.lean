module
public import Erdos931.Grid.Cells.C011To020.GFO012Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray060 : [⟨1,1,2,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray061 : [⟨1,1,2,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray062 : [⟨1,1,2,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray063 : [⟨1,1,2,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray064 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray065 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray066 : [⟨1,1,3,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray067 : [⟨1,1,3,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray068 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray069 : [⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed060To069 : [
  ⟨1,1,2,2,2⟩,
  ⟨1,1,2,3,0⟩,
  ⟨1,1,2,3,1⟩,
  ⟨1,1,2,4,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,0,2⟩,
  ⟨1,1,3,0,3⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,3,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray060 ray061) (all_append _ _ _ ray062 (all_append _ _ _ ray063 ray064))) (all_append _ _ _ (all_append _ _ _ ray065 ray066) (all_append _ _ _ ray067 (all_append _ _ _ ray068 ray069))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed060To069

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray070 : [⟨1,1,3,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray071 : [⟨1,1,3,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray072 : [⟨1,1,3,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray073 : [⟨1,1,3,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray074 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray075 : [⟨1,1,4,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray076 : [⟨1,1,4,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray077 : [⟨1,1,4,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray078 : [⟨1,1,4,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray079 : [⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed070To079 : [
  ⟨1,1,3,1,2⟩,
  ⟨1,1,3,2,0⟩,
  ⟨1,1,3,2,1⟩,
  ⟨1,1,3,3,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,1,4,0,1⟩,
  ⟨1,1,4,0,2⟩,
  ⟨1,1,4,1,0⟩,
  ⟨1,1,4,1,1⟩,
  ⟨1,1,4,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray070 ray071) (all_append _ _ _ ray072 (all_append _ _ _ ray073 ray074))) (all_append _ _ _ (all_append _ _ _ ray075 ray076) (all_append _ _ _ ray077 (all_append _ _ _ ray078 ray079))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed070To079

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

theorem ray080 : [⟨1,1,5,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray081 : [⟨1,1,5,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray082 : [⟨1,1,5,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray083 : [⟨1,1,6,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray084 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray085 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray086 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray087 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray088 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray089 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed080To089 : [
  ⟨1,1,5,0,0⟩,
  ⟨1,1,5,0,1⟩,
  ⟨1,1,5,1,0⟩,
  ⟨1,1,6,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray080 ray081) (all_append _ _ _ ray082 (all_append _ _ _ ray083 ray084))) (all_append _ _ _ (all_append _ _ _ ray085 ray086) (all_append _ _ _ ray087 (all_append _ _ _ ray088 ray089))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.packed080To089
