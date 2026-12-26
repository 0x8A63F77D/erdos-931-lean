module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum32 : case3RowBlockCheck 32 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt32]
  decide +kernel
#print axioms case3Enum32

end Conjectures.Erdos.P931.FourThree
