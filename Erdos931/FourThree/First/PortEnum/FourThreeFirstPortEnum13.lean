module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum13 : firstRowBlockCheck 13 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt13]
  decide +kernel
#print axioms firstEnum13

end Conjectures.Erdos.P931.FourThree
