module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum83 : case2RowBlockCheck 83 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt83]
  decide +kernel
#print axioms case2Enum83

end Conjectures.Erdos.P931.FourThree
