module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum79 : case3RowBlockCheck 79 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt79]
  decide +kernel
#print axioms case3Enum79

end Conjectures.Erdos.P931.FourThree
