module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum4 : case3RowBlockCheck 4 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt4]
  decide +kernel
#print axioms case3Enum4

end Conjectures.Erdos.P931.FourThree
