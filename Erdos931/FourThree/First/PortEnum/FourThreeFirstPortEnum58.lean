module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum58 : firstRowBlockCheck 58 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt58]
  decide +kernel
#print axioms firstEnum58

end Conjectures.Erdos.P931.FourThree
