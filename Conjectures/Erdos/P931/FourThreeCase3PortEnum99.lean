module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum99 : case3RowBlockCheck 99 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt99]
  decide +kernel
#print axioms case3Enum99

end Conjectures.Erdos.P931.FourThree
