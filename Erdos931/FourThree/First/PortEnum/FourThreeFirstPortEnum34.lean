module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum34 : firstRowBlockCheck 34 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt34]
  decide +kernel
#print axioms firstEnum34

end Conjectures.Erdos.P931.FourThree
