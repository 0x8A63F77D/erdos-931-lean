module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum15 : case3RowBlockCheck 15 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt15]
  decide +kernel
#print axioms case3Enum15

end Conjectures.Erdos.P931.FourThree
