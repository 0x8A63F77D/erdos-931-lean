module
public import Erdos931.Grid.Cells.C151To160.GFO154Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154

theorem ray000 : [⟨1,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray001 : [⟨1,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray002 : [⟨1,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray003 : [⟨1,1,0,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray004 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray005 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray006 : [⟨1,1,0,1,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray007 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray008 : [⟨1,1,0,2,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray009 : [⟨1,1,0,3,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray010 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray011 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray012 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray013 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray014 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed000To014 : [
  ⟨1,1,0,0,0⟩,
  ⟨1,1,0,0,1⟩,
  ⟨1,1,0,0,2⟩,
  ⟨1,1,0,0,3⟩,
  ⟨1,1,0,1,0⟩,
  ⟨1,1,0,1,1⟩,
  ⟨1,1,0,1,2⟩,
  ⟨1,1,0,2,0⟩,
  ⟨1,1,0,2,1⟩,
  ⟨1,1,0,3,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray000 (all_append _ _ _ ray001 ray002)) (all_append _ _ _ (all_append _ _ _ ray003 ray004) (all_append _ _ _ ray005 ray006))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray007 ray008) (all_append _ _ _ ray009 ray010)) (all_append _ _ _ (all_append _ _ _ ray011 ray012) (all_append _ _ _ ray013 ray014))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154.packed000To014
