module
public import Erdos931.Grid.Cells.C061To070.GFO064Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064

theorem ray000 : [⟨1,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray001 : [⟨1,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray002 : [⟨1,1,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray003 : [⟨1,1,0,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray004 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray005 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray006 : [⟨1,1,0,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray007 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray008 : [⟨1,1,0,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray009 : [⟨1,1,0,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray010 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray011 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray012 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray013 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray014 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray015 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray016 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray017 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed000To017 : [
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
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray000 ray001) (all_append _ _ _ ray002 ray003)) (all_append _ _ _ (all_append _ _ _ ray004 ray005) (all_append _ _ _ ray006 (all_append _ _ _ ray007 ray008)))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray009 ray010) (all_append _ _ _ ray011 ray012)) (all_append _ _ _ (all_append _ _ _ ray013 ray014) (all_append _ _ _ ray015 (all_append _ _ _ ray016 ray017)))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064.packed000To017

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064

theorem ray018 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray019 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray020 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed018To022 : [
  ⟨1,1,2,1,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray018 ray019) (all_append _ _ _ ray020 (all_append _ _ _ ray021 ray022)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064.packed018To022
