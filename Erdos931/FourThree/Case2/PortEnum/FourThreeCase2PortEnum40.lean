module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum40 : case2RowBlockCheck 40 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt40]
  decide +kernel
#print axioms case2Enum40

end Conjectures.Erdos.P931.FourThree
