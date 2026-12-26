module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum56 : firstRowBlockCheck 56 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt56]
  decide +kernel
#print axioms firstEnum56

end Conjectures.Erdos.P931.FourThree
