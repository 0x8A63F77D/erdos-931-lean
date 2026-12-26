module
public import Erdos931.Grid.Cells.C011To020.GFO013Eight

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray000 : [⟨1,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray0,List.all_nil,Bool.and_true]
theorem ray001 : [⟨1,1,0,0,1⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray1,List.all_nil,Bool.and_true]
theorem ray002 : [⟨1,1,0,0,2⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray2,List.all_nil,Bool.and_true]
theorem ray003 : [⟨1,1,0,0,3⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray3,List.all_nil,Bool.and_true]
theorem ray004 : [⟨1,1,0,0,4⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray4,List.all_nil,Bool.and_true]
theorem ray005 : [⟨1,1,0,0,5⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray5,List.all_nil,Bool.and_true]
theorem ray006 : [⟨1,1,0,0,6⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray6,List.all_nil,Bool.and_true]
theorem ray007 : [⟨1,1,0,0,7⟩].all (check I J base (top :: terms)) = true := by
  simp only [List.all_cons,ray7,List.all_nil,Bool.and_true]

theorem packed000To007 : [
  ⟨1,1,0,0,0⟩,
  ⟨1,1,0,0,1⟩,
  ⟨1,1,0,0,2⟩,
  ⟨1,1,0,0,3⟩,
  ⟨1,1,0,0,4⟩,
  ⟨1,1,0,0,5⟩,
  ⟨1,1,0,0,6⟩,
  ⟨1,1,0,0,7⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray000 (all_append _ _ _ ray001 (all_append _ _ _ ray002 (all_append _ _ _ ray003 (all_append _ _ _ ray004 (all_append _ _ _ ray005 (all_append _ _ _ ray006 ray007)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed000To007
