module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum19 : firstRowBlockCheck 19 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt19]
  decide +kernel
#print axioms firstEnum19

end Conjectures.Erdos.P931.FourThree
