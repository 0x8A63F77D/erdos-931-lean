module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum51 : case3RowBlockCheck 51 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt51]
  decide +kernel
#print axioms case3Enum51

end Conjectures.Erdos.P931.FourThree
