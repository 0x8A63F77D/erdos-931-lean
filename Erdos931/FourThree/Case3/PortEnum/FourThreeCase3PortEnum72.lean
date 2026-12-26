module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum72 : case3RowBlockCheck 72 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt72]
  decide +kernel
#print axioms case3Enum72

end Conjectures.Erdos.P931.FourThree
