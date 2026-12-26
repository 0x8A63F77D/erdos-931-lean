module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum120 : firstRowBlockCheck 120 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt120]
  decide +kernel
#print axioms firstEnum120

end Conjectures.Erdos.P931.FourThree
