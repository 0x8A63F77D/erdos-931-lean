module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum103 : case3RowBlockCheck 103 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt103]
  decide +kernel
#print axioms case3Enum103

end Conjectures.Erdos.P931.FourThree
