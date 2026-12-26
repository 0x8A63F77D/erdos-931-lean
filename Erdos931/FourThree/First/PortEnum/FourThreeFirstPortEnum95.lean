module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum95 : firstRowBlockCheck 95 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt95]
  decide +kernel
#print axioms firstEnum95

end Conjectures.Erdos.P931.FourThree
