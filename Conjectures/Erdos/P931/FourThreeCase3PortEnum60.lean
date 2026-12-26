module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum60 : case3RowBlockCheck 60 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt60]
  decide +kernel
#print axioms case3Enum60

end Conjectures.Erdos.P931.FourThree
