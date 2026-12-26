module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum17 : firstRowBlockCheck 17 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt17]
  decide +kernel
#print axioms firstEnum17

end Conjectures.Erdos.P931.FourThree
