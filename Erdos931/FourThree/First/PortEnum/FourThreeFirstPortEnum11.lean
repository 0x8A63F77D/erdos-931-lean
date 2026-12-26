module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum11 : firstRowBlockCheck 11 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt11]
  decide +kernel
#print axioms firstEnum11

end Conjectures.Erdos.P931.FourThree
