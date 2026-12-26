module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum16 : case3RowBlockCheck 16 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt16]
  decide +kernel
#print axioms case3Enum16

end Conjectures.Erdos.P931.FourThree
