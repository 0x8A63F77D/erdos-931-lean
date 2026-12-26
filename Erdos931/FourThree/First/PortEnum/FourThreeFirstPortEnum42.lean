module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum42 : firstRowBlockCheck 42 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt42]
  decide +kernel
#print axioms firstEnum42

end Conjectures.Erdos.P931.FourThree
