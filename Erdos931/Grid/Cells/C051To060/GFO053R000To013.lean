module
public import Erdos931.Grid.Cells.C051To060.GFO053Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053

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

theorem packed000To013 : [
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
  ⟨1,1,0,3,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray000 (all_append _ _ _ ray001 ray002)) (all_append _ _ _ (all_append _ _ _ ray003 ray004) (all_append _ _ _ ray005 ray006))) (all_append _ _ _ (all_append _ _ _ ray007 (all_append _ _ _ ray008 ray009)) (all_append _ _ _ (all_append _ _ _ ray010 ray011) (all_append _ _ _ ray012 ray013))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053.packed000To013

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053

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
theorem ray026 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray027 : [⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed014To027 : [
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
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,0,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray014 (all_append _ _ _ ray015 ray016)) (all_append _ _ _ (all_append _ _ _ ray017 ray018) (all_append _ _ _ ray019 ray020))) (all_append _ _ _ (all_append _ _ _ ray021 (all_append _ _ _ ray022 ray023)) (all_append _ _ _ (all_append _ _ _ ray024 ray025) (all_append _ _ _ ray026 ray027))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053.packed014To027

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053

theorem ray028 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray029 : [⟨1,1,2,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray030 : [⟨1,1,2,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray031 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray032 : [⟨1,1,3,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray033 : [⟨1,1,3,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray034 : [⟨1,1,4,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray035 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray036 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray037 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray038 : [⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed028To038 : [
  ⟨1,1,2,1,0⟩,
  ⟨1,1,2,1,1⟩,
  ⟨1,1,2,2,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,1,3,0,1⟩,
  ⟨1,1,3,1,0⟩,
  ⟨1,1,4,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩,
  ⟨2,1,0,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray028 ray029) (all_append _ _ _ ray030 (all_append _ _ _ ray031 ray032))) (all_append _ _ _ (all_append _ _ _ ray033 (all_append _ _ _ ray034 ray035)) (all_append _ _ _ ray036 (all_append _ _ _ ray037 ray038))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053.packed028To038
