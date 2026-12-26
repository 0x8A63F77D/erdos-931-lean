module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum76 : firstRowBlockCheck 76 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt76]
  decide +kernel
#print axioms firstEnum76

end Conjectures.Erdos.P931.FourThree
