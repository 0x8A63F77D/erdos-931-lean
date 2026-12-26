module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum100 : firstRowBlockCheck 100 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt100]
  decide +kernel
#print axioms firstEnum100

end Conjectures.Erdos.P931.FourThree
