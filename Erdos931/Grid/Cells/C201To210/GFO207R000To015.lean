module
public import Erdos931.Grid.Cells.C201To210.GFO207Data

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207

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

theorem packed000To015 : [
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
  ⟨1,1,1,2,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray000 ray001) (all_append _ _ _ ray002 ray003)) (all_append _ _ _ (all_append _ _ _ ray004 ray005) (all_append _ _ _ ray006 ray007))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ ray008 ray009) (all_append _ _ _ ray010 ray011)) (all_append _ _ _ (all_append _ _ _ ray012 ray013) (all_append _ _ _ ray014 ray015))))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207.packed000To015

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207

theorem ray016 : [⟨1,1,2,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray017 : [⟨1,1,2,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray018 : [⟨1,1,2,1,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray019 : [⟨1,1,3,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray020 : [⟨1,2,0,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray021 : [⟨1,2,0,0,1⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)
theorem ray022 : [⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := verify (by decide +kernel)

theorem packed016To022 : [
  ⟨1,1,2,0,0⟩,
  ⟨1,1,2,0,1⟩,
  ⟨1,1,2,1,0⟩,
  ⟨1,1,3,0,0⟩,
  ⟨1,2,0,0,0⟩,
  ⟨1,2,0,0,1⟩,
  ⟨1,2,1,0,0⟩].all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ ray016 (all_append _ _ _ ray017 ray018)) (all_append _ _ _ (all_append _ _ _ ray019 ray020) (all_append _ _ _ ray021 ray022)))
  exact joined

end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207.packed016To022
