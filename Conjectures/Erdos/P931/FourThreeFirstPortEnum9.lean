module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum9 : firstRowBlockCheck 9 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt9]
  decide +kernel
#print axioms firstEnum9

end Conjectures.Erdos.P931.FourThree
