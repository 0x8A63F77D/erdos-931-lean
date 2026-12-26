module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum38 : firstRowBlockCheck 38 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt38]
  decide +kernel
#print axioms firstEnum38

end Conjectures.Erdos.P931.FourThree
