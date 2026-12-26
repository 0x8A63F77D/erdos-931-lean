module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum8 : case3RowBlockCheck 8 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt8]
  decide +kernel
#print axioms case3Enum8

end Conjectures.Erdos.P931.FourThree
