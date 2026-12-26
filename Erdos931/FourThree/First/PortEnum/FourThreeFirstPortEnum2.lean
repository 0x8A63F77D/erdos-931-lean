module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum2 : firstRowBlockCheck 2 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt2]
  decide +kernel
#print axioms firstEnum2

end Conjectures.Erdos.P931.FourThree
