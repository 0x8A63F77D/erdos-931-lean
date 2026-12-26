module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum88 : firstRowBlockCheck 88 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt88]
  decide +kernel
#print axioms firstEnum88

end Conjectures.Erdos.P931.FourThree
