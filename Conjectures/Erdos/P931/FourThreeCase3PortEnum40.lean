module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum40 : case3RowBlockCheck 40 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt40]
  decide +kernel
#print axioms case3Enum40

end Conjectures.Erdos.P931.FourThree
