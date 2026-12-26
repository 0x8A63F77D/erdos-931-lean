module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum96 : firstRowBlockCheck 96 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt96]
  decide +kernel
#print axioms firstEnum96

end Conjectures.Erdos.P931.FourThree
