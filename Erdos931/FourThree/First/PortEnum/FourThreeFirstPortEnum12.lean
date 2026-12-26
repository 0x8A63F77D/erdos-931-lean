module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum12 : firstRowBlockCheck 12 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt12]
  decide +kernel
#print axioms firstEnum12

end Conjectures.Erdos.P931.FourThree
