module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum96 : case3RowBlockCheck 96 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt96]
  decide +kernel
#print axioms case3Enum96

end Conjectures.Erdos.P931.FourThree
