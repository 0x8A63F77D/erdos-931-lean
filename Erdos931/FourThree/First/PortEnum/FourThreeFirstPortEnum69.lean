module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum69 : firstRowBlockCheck 69 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt69]
  decide +kernel
#print axioms firstEnum69

end Conjectures.Erdos.P931.FourThree
