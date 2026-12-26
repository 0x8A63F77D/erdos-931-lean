module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum21 : firstRowBlockCheck 21 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt21]
  decide +kernel
#print axioms firstEnum21

end Conjectures.Erdos.P931.FourThree
