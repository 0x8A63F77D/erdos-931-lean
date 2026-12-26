module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum15 : case2RowBlockCheck 15 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt15]
  decide +kernel
#print axioms case2Enum15

end Conjectures.Erdos.P931.FourThree
