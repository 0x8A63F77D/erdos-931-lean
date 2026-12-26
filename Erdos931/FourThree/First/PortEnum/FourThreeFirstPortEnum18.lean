module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum18 : firstRowBlockCheck 18 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt18]
  decide +kernel
#print axioms firstEnum18

end Conjectures.Erdos.P931.FourThree
