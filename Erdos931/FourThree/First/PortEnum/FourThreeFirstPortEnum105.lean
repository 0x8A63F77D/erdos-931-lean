module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum105 : firstRowBlockCheck 105 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt105]
  decide +kernel
#print axioms firstEnum105

end Conjectures.Erdos.P931.FourThree
