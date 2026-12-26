module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum64 : case3RowBlockCheck 64 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt64]
  decide +kernel
#print axioms case3Enum64

end Conjectures.Erdos.P931.FourThree
