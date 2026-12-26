module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum43 : case3RowBlockCheck 43 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt43]
  decide +kernel
#print axioms case3Enum43

end Conjectures.Erdos.P931.FourThree
