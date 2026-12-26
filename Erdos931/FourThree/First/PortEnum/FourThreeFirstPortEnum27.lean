module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum27 : firstRowBlockCheck 27 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt27]
  decide +kernel
#print axioms firstEnum27

end Conjectures.Erdos.P931.FourThree
