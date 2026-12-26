module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum37 : case3RowBlockCheck 37 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt37]
  decide +kernel
#print axioms case3Enum37

end Conjectures.Erdos.P931.FourThree
