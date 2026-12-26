module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum52 : case3RowBlockCheck 52 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt52]
  decide +kernel
#print axioms case3Enum52

end Conjectures.Erdos.P931.FourThree
