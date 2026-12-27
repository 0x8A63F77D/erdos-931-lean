module
public import Erdos931.Grid.Cells.C011To020.GFO017Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

theorem ray000 : [⟨1,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray001 : [⟨1,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray002 : [⟨1,1,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray003 : [⟨1,1,0,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray004 : [⟨1,1,0,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray005 : [⟨1,1,0,0,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray006 : [⟨1,1,0,0,6⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray007 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray008 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray009 : [⟨1,1,0,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray010 : [⟨1,1,0,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed000To010 : [
  ⟨1,1,0,0,0⟩,
  ⟨1,1,0,0,1⟩,
  ⟨1,1,0,0,2⟩,
  ⟨1,1,0,0,3⟩,
  ⟨1,1,0,0,4⟩,
  ⟨1,1,0,0,5⟩,
  ⟨1,1,0,0,6⟩,
  ⟨1,1,0,1,0⟩,
  ⟨1,1,0,1,1⟩,
  ⟨1,1,0,1,2⟩,
  ⟨1,1,0,1,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray000 ray001) (all_append _ _ _ ray002 (all_append _ _ _ ray003 ray004))) (all_append _ _ _ (all_append _ _ _ ray005 (all_append _ _ _ ray006 ray007)) (all_append _ _ _ ray008 (all_append _ _ _ ray009 ray010))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.packed000To010

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

theorem ray011 : [⟨1,1,0,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray012 : [⟨1,1,0,1,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray013 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray014 : [⟨1,1,0,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray015 : [⟨1,1,0,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray016 : [⟨1,1,0,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray017 : [⟨1,1,0,2,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray018 : [⟨1,1,0,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray019 : [⟨1,1,0,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray020 : [⟨1,1,0,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray021 : [⟨1,1,0,3,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed011To021 : [
  ⟨1,1,0,1,4⟩,
  ⟨1,1,0,1,5⟩,
  ⟨1,1,0,2,0⟩,
  ⟨1,1,0,2,1⟩,
  ⟨1,1,0,2,2⟩,
  ⟨1,1,0,2,3⟩,
  ⟨1,1,0,2,4⟩,
  ⟨1,1,0,3,0⟩,
  ⟨1,1,0,3,1⟩,
  ⟨1,1,0,3,2⟩,
  ⟨1,1,0,3,3⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray011 ray012) (all_append _ _ _ ray013 (all_append _ _ _ ray014 ray015))) (all_append _ _ _ (all_append _ _ _ ray016 (all_append _ _ _ ray017 ray018)) (all_append _ _ _ ray019 (all_append _ _ _ ray020 ray021))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.packed011To021

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

theorem ray022 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray023 : [⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray024 : [⟨1,1,0,4,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray025 : [⟨1,1,0,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray026 : [⟨1,1,0,5,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray027 : [⟨1,1,0,6,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray028 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray029 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray030 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray031 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray032 : [⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed022To032 : [
  ⟨1,1,0,4,0⟩,
  ⟨1,1,0,4,1⟩,
  ⟨1,1,0,4,2⟩,
  ⟨1,1,0,5,0⟩,
  ⟨1,1,0,5,1⟩,
  ⟨1,1,0,6,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,0,4⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray022 ray023) (all_append _ _ _ ray024 (all_append _ _ _ ray025 ray026))) (all_append _ _ _ (all_append _ _ _ ray027 (all_append _ _ _ ray028 ray029)) (all_append _ _ _ ray030 (all_append _ _ _ ray031 ray032))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.packed022To032
