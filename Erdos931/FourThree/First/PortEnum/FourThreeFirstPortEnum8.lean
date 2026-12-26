module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum8 : firstRowBlockCheck 8 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt8]
  decide +kernel
#print axioms firstEnum8

end Conjectures.Erdos.P931.FourThree
