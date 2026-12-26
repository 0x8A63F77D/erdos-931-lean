module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum5 : firstRowBlockCheck 5 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt5]
  decide +kernel
#print axioms firstEnum5

end Conjectures.Erdos.P931.FourThree
