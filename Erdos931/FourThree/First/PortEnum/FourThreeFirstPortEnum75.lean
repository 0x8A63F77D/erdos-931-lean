module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum75 : firstRowBlockCheck 75 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt75]
  decide +kernel
#print axioms firstEnum75

end Conjectures.Erdos.P931.FourThree
