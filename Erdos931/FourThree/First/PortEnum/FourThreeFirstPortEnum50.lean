module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum50 : firstRowBlockCheck 50 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt50]
  decide +kernel
#print axioms firstEnum50

end Conjectures.Erdos.P931.FourThree
