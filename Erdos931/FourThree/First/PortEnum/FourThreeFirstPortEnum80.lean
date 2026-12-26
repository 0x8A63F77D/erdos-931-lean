module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum80 : firstRowBlockCheck 80 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt80]
  decide +kernel
#print axioms firstEnum80

end Conjectures.Erdos.P931.FourThree
