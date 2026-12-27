module
public import Erdos931.Grid.Cells.C001To010.GFO004Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004

theorem ray000 : [⟨1,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray001 : [⟨1,1,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray002 : [⟨1,1,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray003 : [⟨1,1,0,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray004 : [⟨1,1,0,0,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray005 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray006 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray007 : [⟨1,1,0,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray008 : [⟨1,1,0,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray009 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray010 : [⟨1,1,0,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray011 : [⟨1,1,0,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray012 : [⟨1,1,0,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray013 : [⟨1,1,0,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray014 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray015 : [⟨1,1,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray016 : [⟨1,1,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray017 : [⟨1,1,1,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray018 : [⟨1,1,1,0,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray019 : [⟨1,1,1,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray020 : [⟨1,1,1,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray021 : [⟨1,1,1,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray022 : [⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray023 : [⟨1,1,1,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray024 : [⟨1,1,1,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray025 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed000To025 : [
  ⟨1,1,0,0,0⟩,
  ⟨1,1,0,0,1⟩,
  ⟨1,1,0,0,2⟩,
  ⟨1,1,0,0,3⟩,
  ⟨1,1,0,0,4⟩,
  ⟨1,1,0,1,0⟩,
  ⟨1,1,0,1,1⟩,
  ⟨1,1,0,1,2⟩,
  ⟨1,1,0,1,3⟩,
  ⟨1,1,0,2,0⟩,
  ⟨1,1,0,2,1⟩,
  ⟨1,1,0,2,2⟩,
  ⟨1,1,0,3,0⟩,
  ⟨1,1,0,3,1⟩,
  ⟨1,1,0,4,0⟩,
  ⟨1,1,1,0,0⟩,
  ⟨1,1,1,0,1⟩,
  ⟨1,1,1,0,2⟩,
  ⟨1,1,1,0,3⟩,
  ⟨1,1,1,1,0⟩,
  ⟨1,1,1,1,1⟩,
  ⟨1,1,1,1,2⟩,
  ⟨1,1,1,2,0⟩,
  ⟨1,1,1,2,1⟩,
  ⟨1,1,1,3,0⟩,
  ⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray000 (all_append _ _ _ ray001 ray002)) (all_append _ _ _ ray003 (all_append _ _ _ ray004 ray005))) (all_append _ _ _ (all_append _ _ _ ray006 (all_append _ _ _ ray007 ray008)) (all_append _ _ _ (all_append _ _ _ ray009 ray010) (all_append _ _ _ ray011 ray012)))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray013 (all_append _ _ _ ray014 ray015)) (all_append _ _ _ ray016 (all_append _ _ _ ray017 ray018))) (all_append _ _ _ (all_append _ _ _ ray019 (all_append _ _ _ ray020 ray021)) (all_append _ _ _ (all_append _ _ _ ray022 ray023) (all_append _ _ _ ray024 ray025)))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004.packed000To025

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004

theorem ray026 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray027 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray028 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray029 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray030 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray031 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray032 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray033 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray036 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,2,0,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨1,2,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray039 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray040 : [⟨1,2,1,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray041 : [⟨1,2,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray042 : [⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed026To042 : [
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,0,0,2⟩,
  ⟨1,2,0,1,0⟩,
  ⟨1,2,1,0,0⟩,
  ⟨1,2,1,0,1⟩,
  ⟨1,2,2,0,0⟩,
  ⟨1,3,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray026 ray027) (all_append _ _ _ ray028 ray029)) (all_append _ _ _ (all_append _ _ _ ray030 ray031) (all_append _ _ _ ray032 ray033))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray034 ray035) (all_append _ _ _ ray036 ray037)) (all_append _ _ _ (all_append _ _ _ ray038 ray039) (all_append _ _ _ ray040 (all_append _ _ _ ray041 ray042)))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004.packed026To042
