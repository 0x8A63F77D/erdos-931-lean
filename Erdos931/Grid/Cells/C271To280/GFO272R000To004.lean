module
public import Erdos931.Grid.Cells.C271To280.GFO272Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272

theorem ray000 : [⟨1,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray001 : [⟨1,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray002 : [⟨1,1,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray003 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray004 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed000To004 : [
  ⟨1,1,0,0,0⟩,
  ⟨1,1,0,0,1⟩,
  ⟨1,1,0,0,2⟩,
  ⟨1,1,0,1,0⟩,
  ⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray000 ray001) (all_append _ _ _ ray002 (all_append _ _ _ ray003 ray004)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272.packed000To004

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272

theorem ray005 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray006 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray007 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray008 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray009 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray010 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed005To010 : [
  ⟨1,1,0,2,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray005 (all_append _ _ _ ray006 ray007)) (all_append _ _ _ ray008 (all_append _ _ _ ray009 ray010)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272.packed005To010
