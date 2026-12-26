module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum68 : case3RowBlockCheck 68 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt68]
  decide +kernel
#print axioms case3Enum68

end Conjectures.Erdos.P931.FourThree
