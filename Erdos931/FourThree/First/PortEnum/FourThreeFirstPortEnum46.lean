module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum46 : firstRowBlockCheck 46 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt46]
  decide +kernel
#print axioms firstEnum46

end Conjectures.Erdos.P931.FourThree
