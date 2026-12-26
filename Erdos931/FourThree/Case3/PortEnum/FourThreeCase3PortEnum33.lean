module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum33 : case3RowBlockCheck 33 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt33]
  decide +kernel
#print axioms case3Enum33

end Conjectures.Erdos.P931.FourThree
