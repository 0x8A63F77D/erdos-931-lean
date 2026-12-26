module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum50 : case3RowBlockCheck 50 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt50]
  decide +kernel
#print axioms case3Enum50

end Conjectures.Erdos.P931.FourThree
