module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum50 : case3RowBlockCheck 50 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt50]
  decide +kernel
#print axioms case3Enum50

end Conjectures.Erdos.P931.FourThree
