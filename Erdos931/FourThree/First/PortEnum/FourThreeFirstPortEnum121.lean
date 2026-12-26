module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum121 : firstRowBlockCheck 121 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt121]
  decide +kernel
#print axioms firstEnum121

end Conjectures.Erdos.P931.FourThree
