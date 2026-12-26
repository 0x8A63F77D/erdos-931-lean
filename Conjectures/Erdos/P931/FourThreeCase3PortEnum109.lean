module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum109 : case3RowBlockCheck 109 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt109]
  decide +kernel
#print axioms case3Enum109

end Conjectures.Erdos.P931.FourThree
