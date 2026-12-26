module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum14 : firstRowBlockCheck 14 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt14]
  decide +kernel
#print axioms firstEnum14

end Conjectures.Erdos.P931.FourThree
