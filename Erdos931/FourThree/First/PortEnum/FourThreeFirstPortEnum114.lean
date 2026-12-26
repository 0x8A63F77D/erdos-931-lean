module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum114 : firstRowBlockCheck 114 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt114]
  decide +kernel
#print axioms firstEnum114

end Conjectures.Erdos.P931.FourThree
