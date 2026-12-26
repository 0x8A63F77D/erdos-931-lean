module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum65 : firstRowBlockCheck 65 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt65]
  decide +kernel
#print axioms firstEnum65

end Conjectures.Erdos.P931.FourThree
