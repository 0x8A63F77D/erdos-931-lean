module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum47 : firstRowBlockCheck 47 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt47]
  decide +kernel
#print axioms firstEnum47

end Conjectures.Erdos.P931.FourThree
