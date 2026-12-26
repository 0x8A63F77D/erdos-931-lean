module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum30 : firstRowBlockCheck 30 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt30]
  decide +kernel
#print axioms firstEnum30

end Conjectures.Erdos.P931.FourThree
