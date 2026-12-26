module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum0 : firstRowBlockCheck 0 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt0]
  decide +kernel
#print axioms firstEnum0

end Conjectures.Erdos.P931.FourThree
