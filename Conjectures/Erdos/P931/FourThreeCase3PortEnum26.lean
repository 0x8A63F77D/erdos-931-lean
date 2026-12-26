module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum26 : case3RowBlockCheck 26 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt26]
  decide +kernel
#print axioms case3Enum26

end Conjectures.Erdos.P931.FourThree
