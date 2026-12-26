module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum44 : firstRowBlockCheck 44 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt44]
  decide +kernel
#print axioms firstEnum44

end Conjectures.Erdos.P931.FourThree
