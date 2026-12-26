module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum89 : case3RowBlockCheck 89 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt89]
  decide +kernel
#print axioms case3Enum89

end Conjectures.Erdos.P931.FourThree
