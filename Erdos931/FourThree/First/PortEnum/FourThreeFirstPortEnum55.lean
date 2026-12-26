module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum55 : firstRowBlockCheck 55 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt55]
  decide +kernel
#print axioms firstEnum55

end Conjectures.Erdos.P931.FourThree
