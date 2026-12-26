module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum91 : case3RowBlockCheck 91 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt91]
  decide +kernel
#print axioms case3Enum91

end Conjectures.Erdos.P931.FourThree
