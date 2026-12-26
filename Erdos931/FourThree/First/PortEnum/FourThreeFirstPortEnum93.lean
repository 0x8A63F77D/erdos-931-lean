module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum93 : firstRowBlockCheck 93 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt93]
  decide +kernel
#print axioms firstEnum93

end Conjectures.Erdos.P931.FourThree
