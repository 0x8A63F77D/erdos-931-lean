module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum119 : case3RowBlockCheck 119 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt119]
  decide +kernel
#print axioms case3Enum119

end Conjectures.Erdos.P931.FourThree
