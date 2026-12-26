module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum41 : firstRowBlockCheck 41 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt41]
  decide +kernel
#print axioms firstEnum41

end Conjectures.Erdos.P931.FourThree
