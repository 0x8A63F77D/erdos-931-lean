module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum124 : firstRowBlockCheck 124 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt124]
  decide +kernel
#print axioms firstEnum124

end Conjectures.Erdos.P931.FourThree
