module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum62 : firstRowBlockCheck 62 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt62]
  decide +kernel
#print axioms firstEnum62

end Conjectures.Erdos.P931.FourThree
