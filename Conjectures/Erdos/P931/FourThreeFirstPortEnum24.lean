module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum24 : firstRowBlockCheck 24 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt24]
  decide +kernel
#print axioms firstEnum24

end Conjectures.Erdos.P931.FourThree
