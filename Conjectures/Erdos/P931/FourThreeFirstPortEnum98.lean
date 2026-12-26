module
public import Conjectures.Erdos.P931.FourThreeFirstPortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstEnum98 : firstRowBlockCheck 98 = true := by
  unfold firstRowBlockCheck
  rw [firstSliceAt98]
  decide +kernel
#print axioms firstEnum98

end Conjectures.Erdos.P931.FourThree
