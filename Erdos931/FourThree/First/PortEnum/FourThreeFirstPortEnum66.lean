module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum66 : firstRowBlockCheck 66 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt66]
  decide +kernel
#print axioms firstEnum66

end Conjectures.Erdos.P931.FourThree
