module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum84 : firstRowBlockCheck 84 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt84]
  decide +kernel
#print axioms firstEnum84

end Conjectures.Erdos.P931.FourThree
