module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum48 : firstRowBlockCheck 48 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt48]
  decide +kernel
#print axioms firstEnum48

end Conjectures.Erdos.P931.FourThree
