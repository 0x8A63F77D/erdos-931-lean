module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum3 : firstRowBlockCheck 3 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt3]
  decide +kernel
#print axioms firstEnum3

end Conjectures.Erdos.P931.FourThree
