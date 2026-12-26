module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum71 : firstRowBlockCheck 71 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt71]
  decide +kernel
#print axioms firstEnum71

end Conjectures.Erdos.P931.FourThree
