module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum39 : firstRowBlockCheck 39 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt39]
  decide +kernel
#print axioms firstEnum39

end Conjectures.Erdos.P931.FourThree
