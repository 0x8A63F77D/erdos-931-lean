module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum101 : firstRowBlockCheck 101 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt101]
  decide +kernel
#print axioms firstEnum101

end Conjectures.Erdos.P931.FourThree
