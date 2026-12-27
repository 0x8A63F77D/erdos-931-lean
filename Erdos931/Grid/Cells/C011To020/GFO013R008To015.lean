module
public import Erdos931.Grid.Cells.C011To020.GFO013Lite

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray008 : [⟨1,1,0,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray009 : [⟨1,1,0,1,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray010 : [⟨1,1,0,1,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray011 : [⟨1,1,0,1,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray012 : [⟨1,1,0,1,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray013 : [⟨1,1,0,1,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray014 : [⟨1,1,0,1,6⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray015 : [⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed008To015 : [
  ⟨1,1,0,1,0⟩,
  ⟨1,1,0,1,1⟩,
  ⟨1,1,0,1,2⟩,
  ⟨1,1,0,1,3⟩,
  ⟨1,1,0,1,4⟩,
  ⟨1,1,0,1,5⟩,
  ⟨1,1,0,1,6⟩,
  ⟨1,1,0,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray008 (all_append _ _ _ ray009 (all_append _ _ _ ray010 (all_append _ _ _ ray011 (all_append _ _ _ ray012 (all_append _ _ _ ray013 (all_append _ _ _ ray014 ray015)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed008To015

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray016 : [⟨1,1,0,2,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray017 : [⟨1,1,0,2,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray018 : [⟨1,1,0,2,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray019 : [⟨1,1,0,2,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray020 : [⟨1,1,0,2,5⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray021 : [⟨1,1,0,3,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray022 : [⟨1,1,0,3,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray023 : [⟨1,1,0,3,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed016To023 : [
  ⟨1,1,0,2,1⟩,
  ⟨1,1,0,2,2⟩,
  ⟨1,1,0,2,3⟩,
  ⟨1,1,0,2,4⟩,
  ⟨1,1,0,2,5⟩,
  ⟨1,1,0,3,0⟩,
  ⟨1,1,0,3,1⟩,
  ⟨1,1,0,3,2⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray016 (all_append _ _ _ ray017 (all_append _ _ _ ray018 (all_append _ _ _ ray019 (all_append _ _ _ ray020 (all_append _ _ _ ray021 (all_append _ _ _ ray022 ray023)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed016To023

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

theorem ray024 : [⟨1,1,0,3,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray025 : [⟨1,1,0,3,4⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray026 : [⟨1,1,0,4,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray027 : [⟨1,1,0,4,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray028 : [⟨1,1,0,4,2⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray029 : [⟨1,1,0,4,3⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray030 : [⟨1,1,0,5,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray031 : [⟨1,1,0,5,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed024To031 : [
  ⟨1,1,0,3,3⟩,
  ⟨1,1,0,3,4⟩,
  ⟨1,1,0,4,0⟩,
  ⟨1,1,0,4,1⟩,
  ⟨1,1,0,4,2⟩,
  ⟨1,1,0,4,3⟩,
  ⟨1,1,0,5,0⟩,
  ⟨1,1,0,5,1⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ ray024 (all_append _ _ _ ray025 (all_append _ _ _ ray026 (all_append _ _ _ ray027 (all_append _ _ _ ray028 (all_append _ _ _ ray029 (all_append _ _ _ ray030 ray031)))))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.packed024To031
