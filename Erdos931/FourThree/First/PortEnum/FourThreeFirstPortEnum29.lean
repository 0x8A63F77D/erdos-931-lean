module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum29 : firstRowBlockCheck 29 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt29]
  decide +kernel
#print axioms firstEnum29

end Conjectures.Erdos.P931.FourThree
