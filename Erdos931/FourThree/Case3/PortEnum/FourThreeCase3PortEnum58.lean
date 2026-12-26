module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum58 : case3RowBlockCheck 58 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt58]
  decide +kernel
#print axioms case3Enum58

end Conjectures.Erdos.P931.FourThree
