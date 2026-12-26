module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum28 : firstRowBlockCheck 28 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt28]
  decide +kernel
#print axioms firstEnum28

end Conjectures.Erdos.P931.FourThree
