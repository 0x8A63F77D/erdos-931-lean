module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum83 : case3RowBlockCheck 83 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt83]
  decide +kernel
#print axioms case3Enum83

end Conjectures.Erdos.P931.FourThree
