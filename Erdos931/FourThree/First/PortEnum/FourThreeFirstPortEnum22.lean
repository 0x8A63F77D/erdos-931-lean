module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum22 : firstRowBlockCheck 22 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt22]
  decide +kernel
#print axioms firstEnum22

end Conjectures.Erdos.P931.FourThree
