module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum47 : case3RowBlockCheck 47 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt47]
  decide +kernel
#print axioms case3Enum47

end Conjectures.Erdos.P931.FourThree
