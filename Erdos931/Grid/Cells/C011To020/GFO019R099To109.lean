module
public import Erdos931.Grid.Cells.C011To020.GFO019Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019

theorem ray099 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray100 : [⟨1,2,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray101 : [⟨1,2,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray102 : [⟨1,2,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray103 : [⟨1,2,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray104 : [⟨1,2,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray105 : [⟨1,2,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray106 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray107 : [⟨1,3,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray108 : [⟨1,3,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray109 : [⟨1,3,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed099To109 : [
  ⟨1,2,2,0,0⟩,
  ⟨1,2,2,0,1⟩,
  ⟨1,2,2,0,2⟩,
  ⟨1,2,2,1,0⟩,
  ⟨1,2,3,0,0⟩,
  ⟨1,2,3,0,1⟩,
  ⟨1,2,4,0,0⟩,
  ⟨1,3,0,0,0⟩,
  ⟨1,3,0,0,1⟩,
  ⟨1,3,0,0,2⟩,
  ⟨1,3,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray099 ray100) (all_append _ _ _ ray101 (all_append _ _ _ ray102 ray103))) (all_append _ _ _ (all_append _ _ _ ray104 (all_append _ _ _ ray105 ray106)) (all_append _ _ _ ray107 (all_append _ _ _ ray108 ray109))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019.packed099To109

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019

theorem ray110 : [⟨1,3,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray111 : [⟨1,3,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray112 : [⟨1,4,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray113 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed110To113 : [
  ⟨1,3,1,0,1⟩,
  ⟨1,3,2,0,0⟩,
  ⟨1,4,0,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray110 ray111) (all_append _ _ _ ray112 ray113))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019.packed110To113
