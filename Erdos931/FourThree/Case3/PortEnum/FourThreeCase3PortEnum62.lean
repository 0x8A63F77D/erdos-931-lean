module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum62 : case3RowBlockCheck 62 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt62]
  decide +kernel
#print axioms case3Enum62

end Conjectures.Erdos.P931.FourThree
