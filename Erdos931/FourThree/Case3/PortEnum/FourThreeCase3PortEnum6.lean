module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum6 : case3RowBlockCheck 6 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt6]
  decide +kernel
#print axioms case3Enum6

end Conjectures.Erdos.P931.FourThree
