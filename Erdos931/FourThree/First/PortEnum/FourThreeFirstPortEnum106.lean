module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum106 : firstRowBlockCheck 106 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt106]
  decide +kernel
#print axioms firstEnum106

end Conjectures.Erdos.P931.FourThree
