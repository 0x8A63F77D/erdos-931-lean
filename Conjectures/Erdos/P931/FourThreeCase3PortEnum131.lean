module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum131 : case3RowBlockCheck 131 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt131]
  decide +kernel
#print axioms case3Enum131

end Conjectures.Erdos.P931.FourThree
