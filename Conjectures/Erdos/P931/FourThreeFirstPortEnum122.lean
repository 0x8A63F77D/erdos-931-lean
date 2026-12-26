module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum122 : firstRowBlockCheck 122 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt122]
  decide +kernel
#print axioms firstEnum122

end Conjectures.Erdos.P931.FourThree
