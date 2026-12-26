module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum15 : case3RowBlockCheck 15 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt15]
  decide +kernel
#print axioms case3Enum15

end Conjectures.Erdos.P931.FourThree
