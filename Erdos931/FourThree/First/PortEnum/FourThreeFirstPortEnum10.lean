module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum10 : firstRowBlockCheck 10 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt10]
  decide +kernel
#print axioms firstEnum10

end Conjectures.Erdos.P931.FourThree
