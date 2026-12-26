module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum107 : case3RowBlockCheck 107 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt107]
  decide +kernel
#print axioms case3Enum107

end Conjectures.Erdos.P931.FourThree
