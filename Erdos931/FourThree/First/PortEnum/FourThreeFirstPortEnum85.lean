module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum85 : firstRowBlockCheck 85 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt85]
  decide +kernel
#print axioms firstEnum85

end Conjectures.Erdos.P931.FourThree
