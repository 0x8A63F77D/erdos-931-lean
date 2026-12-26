module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum48 : case3RowBlockCheck 48 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt48]
  decide +kernel
#print axioms case3Enum48

end Conjectures.Erdos.P931.FourThree
