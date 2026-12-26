module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum110 : case3RowBlockCheck 110 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt110]
  decide +kernel
#print axioms case3Enum110

end Conjectures.Erdos.P931.FourThree
