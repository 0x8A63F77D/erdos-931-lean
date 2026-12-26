module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum102 : firstRowBlockCheck 102 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt102]
  decide +kernel
#print axioms firstEnum102

end Conjectures.Erdos.P931.FourThree
