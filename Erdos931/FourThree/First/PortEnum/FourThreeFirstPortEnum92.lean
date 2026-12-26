module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum92 : firstRowBlockCheck 92 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt92]
  decide +kernel
#print axioms firstEnum92

end Conjectures.Erdos.P931.FourThree
