module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum82 : case3RowBlockCheck 82 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt82]
  decide +kernel
#print axioms case3Enum82

end Conjectures.Erdos.P931.FourThree
