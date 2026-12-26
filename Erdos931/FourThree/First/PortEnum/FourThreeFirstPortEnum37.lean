module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum37 : firstRowBlockCheck 37 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt37]
  decide +kernel
#print axioms firstEnum37

end Conjectures.Erdos.P931.FourThree
