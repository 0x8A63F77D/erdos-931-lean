module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum123 : case3RowBlockCheck 123 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt123]
  decide +kernel
#print axioms case3Enum123

end Conjectures.Erdos.P931.FourThree
