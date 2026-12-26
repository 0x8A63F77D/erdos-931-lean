module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum86 : case3RowBlockCheck 86 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt86]
  decide +kernel
#print axioms case3Enum86

end Conjectures.Erdos.P931.FourThree
