module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum64 : case2RowBlockCheck 64 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt64]
  decide +kernel
#print axioms case2Enum64

end Conjectures.Erdos.P931.FourThree
