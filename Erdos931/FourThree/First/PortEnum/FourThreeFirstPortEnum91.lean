module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum91 : firstRowBlockCheck 91 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt91]
  decide +kernel
#print axioms firstEnum91

end Conjectures.Erdos.P931.FourThree
