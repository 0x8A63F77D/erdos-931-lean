module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum83 : firstRowBlockCheck 83 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt83]
  decide +kernel
#print axioms firstEnum83

end Conjectures.Erdos.P931.FourThree
