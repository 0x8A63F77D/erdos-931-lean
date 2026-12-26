module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum115 : firstRowBlockCheck 115 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt115]
  decide +kernel
#print axioms firstEnum115

end Conjectures.Erdos.P931.FourThree
