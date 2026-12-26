module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum118 : firstRowBlockCheck 118 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt118]
  decide +kernel
#print axioms firstEnum118

end Conjectures.Erdos.P931.FourThree
