module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum77 : case3RowBlockCheck 77 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt77]
  decide +kernel
#print axioms case3Enum77

end Conjectures.Erdos.P931.FourThree
