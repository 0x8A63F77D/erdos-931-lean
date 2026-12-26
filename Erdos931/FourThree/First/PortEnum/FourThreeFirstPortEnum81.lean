module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum81 : firstRowBlockCheck 81 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt81]
  decide +kernel
#print axioms firstEnum81

end Conjectures.Erdos.P931.FourThree
