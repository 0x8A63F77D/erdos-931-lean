module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum70 : firstRowBlockCheck 70 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt70]
  decide +kernel
#print axioms firstEnum70

end Conjectures.Erdos.P931.FourThree
