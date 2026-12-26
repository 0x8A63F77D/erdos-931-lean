module
public import Erdos931.Grid.Cells.C001To010.GFO006Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

theorem ray000 : [⟨1,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray001 : [⟨1,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray002 : [⟨1,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray003 : [⟨1,1,0,0,3⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray004 : [⟨1,1,0,0,4⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray005 : [⟨1,1,0,0,5⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray006 : [⟨1,1,0,0,6⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray007 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := by decide +kernel
theorem ray008 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by decide +kernel

theorem packed000To008 : [
  ⟨1,1,0,0,0⟩,
  ⟨1,1,0,0,1⟩,
  ⟨1,1,0,0,2⟩,
  ⟨1,1,0,0,3⟩,
  ⟨1,1,0,0,4⟩,
  ⟨1,1,0,0,5⟩,
  ⟨1,1,0,0,6⟩,
  ⟨1,1,0,1,0⟩,
  ⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray000 ray001) (all_append _ _ _ ray002 ray003)) (all_append _ _ _ (all_append _ _ _ ray004 ray005) (all_append _ _ _ ray006 (all_append _ _ _ ray007 ray008))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.packed000To008
