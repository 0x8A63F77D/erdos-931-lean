module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum107 : firstRowBlockCheck 107 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt107]
  decide +kernel
#print axioms firstEnum107

end Conjectures.Erdos.P931.FourThree
