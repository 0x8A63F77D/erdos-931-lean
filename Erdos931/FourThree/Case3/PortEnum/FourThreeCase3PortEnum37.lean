module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum37 : case3RowBlockCheck 37 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt37]
  decide +kernel
#print axioms case3Enum37

end Conjectures.Erdos.P931.FourThree
