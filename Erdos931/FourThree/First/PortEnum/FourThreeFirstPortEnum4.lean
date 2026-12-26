module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum4 : firstRowBlockCheck 4 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt4]
  decide +kernel
#print axioms firstEnum4

end Conjectures.Erdos.P931.FourThree
