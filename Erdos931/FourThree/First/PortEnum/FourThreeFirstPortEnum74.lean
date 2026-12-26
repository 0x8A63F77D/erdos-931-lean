module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum74 : firstRowBlockCheck 74 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt74]
  decide +kernel
#print axioms firstEnum74

end Conjectures.Erdos.P931.FourThree
