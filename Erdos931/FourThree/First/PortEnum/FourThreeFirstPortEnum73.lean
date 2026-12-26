module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum73 : firstRowBlockCheck 73 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt73]
  decide +kernel
#print axioms firstEnum73

end Conjectures.Erdos.P931.FourThree
