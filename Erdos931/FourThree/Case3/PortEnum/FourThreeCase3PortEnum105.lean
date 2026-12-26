module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum105 : case3RowBlockCheck 105 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt105]
  decide +kernel
#print axioms case3Enum105

end Conjectures.Erdos.P931.FourThree
