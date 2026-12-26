module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum86 : firstRowBlockCheck 86 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt86]
  decide +kernel
#print axioms firstEnum86

end Conjectures.Erdos.P931.FourThree
