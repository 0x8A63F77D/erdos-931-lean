module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum40 : case3RowBlockCheck 40 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt40]
  decide +kernel
#print axioms case3Enum40

end Conjectures.Erdos.P931.FourThree
