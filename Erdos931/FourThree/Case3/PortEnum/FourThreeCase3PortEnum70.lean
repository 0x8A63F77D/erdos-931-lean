module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum70 : case3RowBlockCheck 70 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt70]
  decide +kernel
#print axioms case3Enum70

end Conjectures.Erdos.P931.FourThree
