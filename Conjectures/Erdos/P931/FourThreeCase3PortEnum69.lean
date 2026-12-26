module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum69 : case3RowBlockCheck 69 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt69]
  decide +kernel
#print axioms case3Enum69

end Conjectures.Erdos.P931.FourThree
