module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum77 : firstRowBlockCheck 77 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt77]
  decide +kernel
#print axioms firstEnum77

end Conjectures.Erdos.P931.FourThree
