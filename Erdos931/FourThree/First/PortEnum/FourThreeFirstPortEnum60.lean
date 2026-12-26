module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum60 : firstRowBlockCheck 60 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt60]
  decide +kernel
#print axioms firstEnum60

end Conjectures.Erdos.P931.FourThree
