module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum40 : firstRowBlockCheck 40 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt40]
  decide +kernel
#print axioms firstEnum40

end Conjectures.Erdos.P931.FourThree
