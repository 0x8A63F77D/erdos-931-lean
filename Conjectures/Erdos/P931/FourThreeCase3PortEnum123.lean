module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum123 : case3RowBlockCheck 123 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt123]
  decide +kernel
#print axioms case3Enum123

end Conjectures.Erdos.P931.FourThree
