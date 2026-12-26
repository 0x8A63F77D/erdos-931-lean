module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum97 : case3RowBlockCheck 97 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt97]
  decide +kernel
#print axioms case3Enum97

end Conjectures.Erdos.P931.FourThree
