module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum103 : firstRowBlockCheck 103 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt103]
  decide +kernel
#print axioms firstEnum103

end Conjectures.Erdos.P931.FourThree
