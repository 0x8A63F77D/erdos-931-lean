module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum78 : firstRowBlockCheck 78 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt78]
  decide +kernel
#print axioms firstEnum78

end Conjectures.Erdos.P931.FourThree
