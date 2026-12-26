module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum113 : firstRowBlockCheck 113 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt113]
  decide +kernel
#print axioms firstEnum113

end Conjectures.Erdos.P931.FourThree
