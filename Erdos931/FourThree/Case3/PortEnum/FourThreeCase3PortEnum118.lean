module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum118 : case3RowBlockCheck 118 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt118]
  decide +kernel
#print axioms case3Enum118

end Conjectures.Erdos.P931.FourThree
