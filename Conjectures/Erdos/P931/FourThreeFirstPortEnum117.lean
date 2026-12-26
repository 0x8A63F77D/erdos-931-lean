module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum117 : firstRowBlockCheck 117 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt117]
  decide +kernel
#print axioms firstEnum117

end Conjectures.Erdos.P931.FourThree
