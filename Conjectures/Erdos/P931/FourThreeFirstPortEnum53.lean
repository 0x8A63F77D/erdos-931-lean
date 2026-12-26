module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum53 : firstRowBlockCheck 53 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt53]
  decide +kernel
#print axioms firstEnum53

end Conjectures.Erdos.P931.FourThree
