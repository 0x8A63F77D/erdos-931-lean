module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum87 : firstRowBlockCheck 87 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt87]
  decide +kernel
#print axioms firstEnum87

end Conjectures.Erdos.P931.FourThree
